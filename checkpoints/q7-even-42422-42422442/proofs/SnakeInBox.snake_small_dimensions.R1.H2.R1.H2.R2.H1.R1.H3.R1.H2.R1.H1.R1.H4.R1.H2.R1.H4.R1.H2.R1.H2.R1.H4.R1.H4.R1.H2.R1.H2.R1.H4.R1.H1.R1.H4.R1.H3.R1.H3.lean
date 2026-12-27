import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s36295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269888064) (lf 118753161773070) (lf 57349)) (node (lf 62125695688745) (lf 92369446633512) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769431) (lf 94563100852268) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957968363702) (lf 138004279394316) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 774711505823563816) (lf 1153049058962374692) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 139648446742604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 9372062977818008420398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953183) (lf 882795697320525860) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1581213) (lf 98966986031156) (lf 1153040265016705092) (lf 1581213)) (node (lf 4362592287) (lf 819742001116659742) (lf 4362592287) (lf 4362592287)) (node (lf 108807751488355205487820872) (lf 100063075106870) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375405) (lf 138004682702958) (lf 3375405) (lf 3375405))) (node (node (lf 10920688686960707141640) (lf 13087014988) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729259970569) (lf 9297969753449839362088) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990771) (lf 1144050653250650188) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 1130538762238869612) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7158066364012550996100) (lf 136350381867128) (lf 140747420860436) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 810743600907714606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778267) (lf 1144008871808598060) (lf 778267) (lf 778267)) (node (lf 136905775554745) (lf 138001863180302) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2080563219) (lf 1134999476013858856) (lf 1153040263003439142) (lf 2080563219)) (node (lf 1116998273120764072) (lf 6346436652957855711262) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1876069) (lf 98962489540660) (lf 1876069) (lf 1876069)) (node (lf 141304157634752) (lf 138001058676774) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 88255274414891845003001860) (lf 100066497790006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 1134993975838048286) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 105559559340096) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 1098986071620747332) (lf 3506487) (lf 3506487))) (node (node (lf 7181033515) (lf 1135024766928781398) (lf 7181033515) (lf 7181033515)) (node (lf 130856783528134) (lf 1116985074618269736) (lf 130856783528134) (lf 130856783528134)) (node (lf 13724936101522781798452) (lf 1144050653250650224) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3178869) (lf 82466593488904) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 1107967979624464406) (lf 1006706695)) (node (lf 9002857885867424759972) (lf 98966516400180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 819750796135940142) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 137998641790996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782210711) (lf 107213927350316) (lf 140750776483888) (lf 118209782210711)) (node (lf 1564851) (lf 774706002426953758) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 1116991671688233012) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 12349300784) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 105559559241763) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1144001175227203614) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 1144019866925006912) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 1107994370387132486) (lf 3227973) (lf 3227973))) (node (node (lf 90673421238059478307602444) (lf 138549404860528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443449493) (lf 1116985074618597416) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 16845832200) (lf 16980549813) (lf 16980549813)) (node (lf 3416479) (lf 129754720993288) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899282953) (lf 963877533244899358) (lf 101166076002340) (lf 4899282953)) (node (lf 101717107957927) (lf 105563586035776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 963865983540887598) (lf 1827031) (lf 1827031)) (node (lf 14020088513050138345532) (lf 101165472858134) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 253979) (lf 107214061273134) (lf 140750643200068) (lf 253979)) (node (lf 8389107765) (lf 9297942726354516951070) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 9371810780636921724982) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 138005084799024) (lf 3408159) (lf 3408159))) (node (node (lf 6715398561535624495238) (lf 117660831105096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504451858498) (lf 9371720700947792756776) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140203773485231) (lf 139646433361992) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539287) (lf 140754334449752) (lf 3539287) (lf 3539287))) (node (node (lf 25841409253391) (lf 864778000343236638) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 810742498443296812) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 138005219033096) (lf 140204444672243) (lf 140204444672243)) (node (lf 86871888125982) (lf 140753326931976) (lf 86871888125982) (lf 86871888125982))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469605443) (lf 1071975465952673806) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 783720903631814700) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 94564443062316) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 134150821412876) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220629) (lf 819747494782369827) (lf 101166210220070) (lf 1220629)) (node (lf 136901614297269) (lf 1135024764311535702) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 7896026217641687826484) (lf 1876163) (lf 1876163)) (node (lf 9445881521099733975230) (lf 1044925283906158628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 1116991674574110772) (lf 8560262136579375169606) (lf 319523)) (node (lf 8523341879) (lf 864777994706092062) (lf 8523341879) (lf 8523341879)) (node (lf 108807751488355205487591464) (lf 1116992771199991862) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 17181376667) (lf 3408175) (lf 3408175))) (node (node (lf 128105521160359) (lf 13087146060) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 819747497601056808) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 1135024762163822678) (lf 16577880275) (lf 16577880275)) (node (lf 3260777) (lf 1130538762373087342) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483101701) (lf 138551552606332) (lf 738672805482364950) (lf 2483101701)) (node (lf 64324987297813) (lf 95667981221934) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 6715425586424339398702) (lf 1810643) (lf 1810643)) (node (lf 136905775456473) (lf 138004279394318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691241495) (lf 810742501865848876) (lf 1153051258119880742) (lf 3691241495)) (node (lf 499739) (lf 7084306415907579953182) (lf 499739) (lf 499739)) (node (lf 7047258149) (lf 963869282075770932) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1130512369261789222) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 1135007169977540662) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 86868935409694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224444023324234301610) (lf 1144019866924712000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 140750642962500) (lf 3506491) (lf 3506491))) (node (node (lf 11745452171) (lf 7516979267) (lf 11745452171) (lf 11745452171)) (node (lf 1990867) (lf 92365419806760) (lf 1990867) (lf 1990867)) (node (lf 136905641320629) (lf 16844423176) (lf 136905641320629) (lf 136905641320629)) (node (lf 3252619) (lf 140748494503944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 878301993499017246) (lf 1044936278686892054) (lf 1543626759)) (node (lf 9002857885867424645268) (lf 864791194482769974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 9371765740242601426990) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1130512368053829652) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851410) (lf 1144008874291871788) (lf 140753058463792) (lf 963870386419851410)) (node (lf 1466539) (lf 9150359766565317345310) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 1135006070466281524) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 138001863180336) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 105564055928896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 9298275992726942973982) (lf 1614019) (lf 1614019)) (node (lf 138554371817644) (lf 6443073608) (lf 138554371817644) (lf 138554371817644)) (node (lf 3162439) (lf 140754334302278) (lf 3162439) (lf 3162439))) (node (node (lf 1062952877763674276) (lf 1135043456478969976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269854691476) (lf 6715398563727063498796) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528440377431) (lf 138001997414408) (lf 66528440377431) (lf 66528440377431)) (node (lf 3539325) (lf 1044942872669356040) (lf 3539325) (lf 3539325)))) (node (node (node (lf 111062084173963) (lf 107212987695134) (lf 1044925280483147812) (lf 111062084173963)) (node (lf 101717107859607) (lf 1144019868938387520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826975) (lf 1144009971320061998) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345131228) (lf 891797948437413910) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 95668451278894) (lf 1062977067757174888) (lf 1269899)) (node (lf 12953559197) (lf 810734799445983262) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 1116992771199664182) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 17181925424) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707295297670) (lf 13087146056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 7895990182247599030312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 117654187327564) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 1130534363923857512) (lf 3318163) (lf 3318163))) (node (node (lf 91277957943850287122169870) (lf 86871888363550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415303) (lf 819749695282135084) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 85222083428364) (lf 140204444672215) (lf 140204444672215)) (node (lf 94568469520428) (lf 140748494503948) (lf 94568469520428) (lf 94568469520428))))) (node (node (node (node (lf 1335429) (lf 117660831678550) (lf 140753461166094) (lf 1335429)) (node (lf 11216124835161333661736) (lf 94568469561388) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711885015) (lf 963864884700430380) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077785) (lf 85222083428366) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 92369916100648) (lf 1107976775717486630) (lf 10537312403)) (node (lf 106115288703145) (lf 138548935098464) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 9297978767246163886132) (lf 1892547) (lf 1892547)) (node (lf 141304359002305) (lf 1098968479434702884) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368227) (lf 864791194952532022) (lf 1153051260267364422) (lf 1368227)) (node (lf 12953575607) (lf 864777997390446622) (lf 12953575607) (lf 12953575607)) (node (lf 136355080093924) (lf 105558217130048) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244337) (lf 972885282054144068) (lf 3244337) (lf 3244337))) (node (node (lf 127554691580068) (lf 139648916504652) (lf 127554691580068) (lf 127554691580068)) (node (lf 12249124504285601153092) (lf 864783492532666408) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528306159669) (lf 9298276023513268551766) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309933) (lf 3221323784) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483200005) (lf 756694358199435294) (lf 747680004737122326) (lf 2483200005)) (node (lf 11363716799950764670996) (lf 1116988375569465390) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827027) (lf 810743596881182766) (lf 1827027) (lf 1827027)) (node (lf 141303956283609) (lf 138004682096654) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 30238650327059) (lf 107213927022636) (lf 118759604551728) (lf 30238650327059)) (node (lf 1007679) (lf 9150341752166807830558) (lf 1007679) (lf 1007679)) (node (lf 7852564517) (lf 1135006070465986612) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1062940781927301158) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 107215269199936) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223011888) (lf 963857188119035934) (lf 175926223011888) (lf 175926223011888)) (node (lf 68726792478765) (lf 9298122889031309770816) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 1044943975603830854) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131685) (lf 138549404860512) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443449555) (lf 963862685677174824) (lf 16443449555) (lf 16443449555)) (node (lf 139104933028069) (lf 85222217662472) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424633) (lf 140748628738056) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764917767) (lf 878307491057238046) (lf 140749837615126) (lf 4764917767)) (node (lf 65425170161703) (lf 100066027896886) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980353181) (lf 864786792409727022) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 1062934734143586324) (lf 2089211) (lf 2089211))) (node (node (lf 1543675913) (lf 878301994572759086) (lf 1099009158747635760) (lf 1543675913)) (node (lf 2056363) (lf 6715398556030482104350) (lf 2056363) (lf 2056363)) (node (lf 7047274535) (lf 9372080995515052818484) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 138003205521456) (lf 3244303) (lf 3244303))) (node (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 6641602578033813061672) (lf 1613893) (lf 1613893)) (node (lf 69826572574827) (lf 117655261069384) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342663) (lf 1130533263338471512) (lf 3342663) (lf 3342663))) (node (node (lf 129754989961380) (lf 1144052854756982908) (lf 129754989961380) (lf 129754989961380)) (node (lf 1761367) (lf 783720899605282860) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 138004279394312) (lf 66528440148023) (lf 66528440148023)) (node (lf 3441023) (lf 1044943972181000200) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9887797121270128132100) (lf 1116982328389730334) (lf 140748494602276) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 136349911810120) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348696) (lf 9298122879135705120814) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9335178535360133824700) (lf 1062934734277804054) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399830) (lf 1135014320159031342) (lf 140753327554668) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9150395795362336374814) (lf 16980091061) (lf 16980091061)) (node (lf 15503777959) (lf 100062001201206) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 138001998348358) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 138546787188803) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 9371729708147047514152) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946225) (lf 1144031961552699468) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473761) (lf 1130538761970434152) (lf 3473761) (lf 3473761))) (node (node (lf 130853629149350) (lf 1144001177240715294) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798002144061571270) (lf 9150404810258172526636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 10402267148) (lf 136905775308983) (lf 136905775308983)) (node (lf 107214061928494) (lf 140751984590860) (lf 107214061928494) (lf 107214061928494))))) (node (node (node (node (lf 1597575) (lf 13087506528) (lf 738671705970737172) (lf 1597575)) (node (lf 12282405043) (lf 94568469889068) (lf 12282405043) (lf 12282405043)) (node (lf 1007709) (lf 9371909854331165917228) (lf 1007709) (lf 1007709)) (node (lf 1693419988264484952) (lf 10402267150) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12147990677) (lf 107213658783784) (lf 1107986674543935526) (lf 12147990677)) (node (lf 864792845495992488) (lf 139648446742640) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925283) (lf 864790090944610356) (lf 1925283) (lf 1925283)) (node (lf 1157564759124410560) (lf 91262686642203) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 29140078370853) (lf 963877534855512118) (lf 1153051262549065832) (lf 29140078370853)) (node (lf 12819292335) (lf 86866519457822) (lf 12819292335) (lf 12819292335)) (node (lf 136355080093864) (lf 1116998268757803072) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424565) (lf 1062957274601717828) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 117654187327555) (lf 1400875) (lf 1400875)) (node (lf 1827015) (lf 92364077596712) (lf 1827015) (lf 1827015)) (node (lf 68727329300533) (lf 139646433362016) (lf 68727329300533) (lf 68727329300533)) (node (lf 3375473) (lf 129749619949576) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 783715955963707422) (lf 972859988790083606) (lf 13221666949)) (node (lf 134702591025301) (lf 864790094971142196) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 9371756733043346669614) (lf 1728715) (lf 1728715)) (node (lf 136905641107641) (lf 17181925390) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118208171532435) (lf 94568939520044) (lf 134152767569968) (lf 118208171532435)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 9150548929844295155764) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 1130537658029604902) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 963875879145439267) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 9371909846634584522782) (lf 12953559225) (lf 12953559225)) (node (lf 68726792429645) (lf 1135012667535917120) (lf 68726792429645) (lf 68726792429645)) (node (lf 3522881) (lf 1071965573368102982) (lf 3522881) (lf 3522881))) (node (node (lf 59926403915789) (lf 139646433230915) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482329) (lf 92366493712424) (lf 16443482329) (lf 16443482329)) (node (lf 136905641205941) (lf 137999849668616) (lf 136905641205941) (lf 136905641205941)) (node (lf 3187075) (lf 17180262408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 86866519416862) (lf 1153051257046138902) (lf 13356032135)) (node (lf 11437512784544503578646) (lf 1144014371380248630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338079) (lf 9371810776238875213870) (lf 6510338079) (lf 6510338079)) (node (lf 68727329366109) (lf 747682760361295894) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 153933104447496) (lf 95662343831587) (lf 140753863868464) (lf 153933104447496)) (node (lf 4362575925) (lf 7895990176750040891422) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 864791190456238134) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 138004547862576) (lf 3375385) (lf 3375385))) (node (node (lf 127004935774343) (lf 1144019866924638272) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940561512599404548) (lf 7895981175048344272936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69826572574767) (lf 138546787385416) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359063) (lf 1108004265991782488) (lf 3359063) (lf 3359063))) (node (node (lf 61026184060971) (lf 774706007795662878) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426780905495) (lf 7084360466799689891884) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 138004682096648) (lf 69826975162423) (lf 69826975162423)) (node (lf 100066497421366) (lf 1062968266563715080) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 1215997189164187654) (lf 1135014319085289502) (lf 1098979475154960420) (lf 1215997189164187654)) (node (lf 7010591510958326464662) (lf 10469769292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1135002771931267118) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 90170355744804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581552459926) (lf 864790095440904244) (lf 7969885260326791331908) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 819741998432305182) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66528037642313) (lf 1144014369366573110) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 138004280049768) (lf 3227943) (lf 3227943))) (node (node (lf 26940786647049) (lf 117653516156995) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 810740297004122152) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577312605488510992432) (lf 139646433230924) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3162467) (lf 1071986464089030764) (lf 3162467) (lf 3162467))) (node (node (lf 26941189365801) (lf 864783497901375528) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061472918) (lf 7896071249239915102252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 108862053597196) (lf 140204310323383) (lf 140204310323383)) (node (lf 100066027659318) (lf 140748494503950) (lf 100066027659318) (lf 100066027659318)))))) (node (node (node (node (node (lf 90117) (lf 10469572675) (lf 17180262414) (lf 90117)) (node (lf 62126769446959) (lf 1116985077034582056) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 963864884029227052) (lf 6510288983) (lf 6510288983)) (node (lf 9372063017957968232630) (lf 129752774836236) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013707411) (lf 783718697226534947) (lf 9076861023945032040484) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 117658213941334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 9372080992216517935150) (lf 1892581) (lf 1892581)) (node (lf 141304358887615) (lf 891802896575283236) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12886196380) (lf 98962489499700) (lf 1153049061109858372) (lf 12886196380)) (node (lf 8523358271) (lf 9150404802561591132190) (lf 8523358271) (lf 8523358271)) (node (lf 108807751488355205487820840) (lf 1116992771199860790) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391789) (lf 138005085356148) (lf 3391789) (lf 3391789))) (node (node (lf 10920940892388331929636) (lf 7516815395) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333745161) (lf 9371756729744811786280) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986913395) (lf 1144052852273938508) (lf 7986913395) (lf 7986913395)) (node (lf 3342691) (lf 140754334613612) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1089541) (lf 136352529350776) (lf 972878684514615316) (lf 1089541)) (node (lf 1482805) (lf 819750800162471982) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 1144008871808729132) (lf 680011) (lf 680011)) (node (lf 141303956300009) (lf 108862053597198) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3691175955) (lf 1144006675268616232) (lf 1153049059096592422) (lf 3691175955)) (node (lf 516157) (lf 6420223629252828135454) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 98963563282484) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 882796796832153638) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1116992774085738550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 1144001175227007006) (lf 17114325151) (lf 17114325151)) (node (lf 15906726091) (lf 105560633081920) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 1130537660042870852) (lf 3359035) (lf 3359035))) (node (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 1134999473396187176) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 1144052852273938544) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3277173) (lf 101165136265224) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1543577607) (lf 810734798842003486) (lf 140747555078166) (lf 1543577607)) (node (lf 9002857885867424759956) (lf 1116991674104348724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 819750797209681966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360920) (lf 138001058529300) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118209782145159) (lf 1116987276527599660) (lf 1044953867785797680) (lf 118209782145159)) (node (lf 1564843) (lf 7895981169550786134046) (lf 1564843) (lf 1564843)) (node (lf 16443547845) (lf 1135006070466150452) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 12349038640) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 105564055797824) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1116979577060458526) (lf 581699) (lf 581699)) (node (lf 138554371817700) (lf 9372062987713613070400) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 1130538759688732742) (lf 3260741) (lf 3260741))) (node (node (lf 130303739125925) (lf 138551552344176) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443285653) (lf 1134999473396514856) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 107762541953032) (lf 16443547829) (lf 16443547829)) (node (lf 3441021) (lf 17181376520) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205152082650513412) (lf 86867861331998) (lf 882795691481890852) (lf 9740205152082650513412)) (node (lf 135802102669491) (lf 105563586166848) (lf 135802102669491) (lf 135802102669491)) (node (lf 17114587351) (lf 95663954690094) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 101165137092630) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 963877534318641198) (lf 972886383511928902) (lf 1286299)) (node (lf 8389107757) (lf 9371729702649489375262) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 963870381587365942) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 135250333057072) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707362447522) (lf 10939531336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 6715398561528040243240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943791) (lf 1135043453861691464) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 1062977065811017832) (lf 3277145) (lf 3277145))) (node (node (lf 61026049810471) (lf 86871888166942) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 9150395803058917769260) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 17181138952) (lf 136905775538391) (lf 136905775538391)) (node (lf 107212988186654) (lf 140753461166088) (lf 107212988186654) (lf 107212988186654))))) (node (node (node (node (lf 1106053) (lf 13087506508) (lf 140751984590862) (lf 1106053)) (node (lf 62126769446953) (lf 810742501396086828) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 94565516804140) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 135250333057036) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 819747502097350696) (lf 972868784883105830) (lf 3556941843)) (node (lf 106115288719529) (lf 1144031963566293078) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876131) (lf 819754094670823476) (lf 1876131) (lf 1876131)) (node (lf 9445881521099197104318) (lf 1130531060825522212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 1135006073083625524) (lf 1153040265150922822) (lf 352291)) (node (lf 4228243487) (lf 864777994974527518) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205353373736) (lf 1144014369366868022) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 17181925560) (lf 3457327) (lf 3457327))) (node (node (lf 128105521160357) (lf 136347495530563) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663115) (lf 819747498674798632) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 1144031961552781398) (lf 16577880243) (lf 16577880243)) (node (lf 3309929) (lf 140754334629998) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 139648916750462) (lf 828752501456273430) (lf 4630585349)) (node (lf 11363464594523139899412) (lf 963865988238589998) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810635) (lf 7084360467899201519662) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 129752774836238) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838725143) (lf 819749701120606252) (lf 1153052357631524902) (lf 5838725143)) (node (lf 1007677) (lf 756691603917439006) (lf 1007677) (lf 1007677)) (node (lf 7315693637) (lf 98962489573428) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 1130522264866586662) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 1144014371850010678) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 1116979577060163614) (lf 175926223028284) (lf 175926223028284)) (node (lf 1941613) (lf 963875879816708160) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 140754334285892) (lf 3522875) (lf 3522875))) (node (node (lf 15772016811) (lf 13087146080) (lf 15772016811) (lf 15772016811)) (node (lf 1728659) (lf 92366493548584) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 10401988616) (lf 16980549875) (lf 16980549875)) (node (lf 3277175) (lf 91262686642184) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2617368583) (lf 864777994168983582) (lf 1062950677196406806) (lf 2617368583)) (node (lf 1499191) (lf 100066027700278) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 864786790799114286) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1130522263658627092) (lf 1040507) (lf 1040507))) (node (node (lf 963870385950048390) (lf 1144021519279570988) (lf 1071986461069115440) (lf 963870385950048390)) (node (lf 1466523) (lf 9297933719155262193694) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 1144013269855240244) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 108862053597232) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 107215269527616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 9372062969021915398174) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598572) (lf 136347495530568) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211591) (lf 1044953871208480856) (lf 3211591) (lf 3211591))) (node (node (lf 129753983303844) (lf 1135043453861691459) (lf 129753983303844) (lf 129753983303844)) (node (lf 1098997070428668052) (lf 7084333445201925619756) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66528440377399) (lf 118757658394632) (lf 66528440377399) (lf 66528440377399)) (node (lf 3359103) (lf 1107993268392067080) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217674763) (lf 89620801781790) (lf 1062939679261065252) (lf 42334217674763)) (node (lf 135802102669479) (lf 10469605448) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587295) (lf 963865984212058158) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131196) (lf 1130522263792844822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651873428) (lf 107214061568046) (lf 140753059119208) (lf 990895282651873428)) (node (lf 16980123837) (lf 7896017198347805163550) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 1135007169977581622) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 107764488822852) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 136350381572168) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 783718700582027304) (lf 15503909063) (lf 15503909063)) (node (lf 17114718383) (lf 117655261069388) (lf 17114718383) (lf 17114718383)) (node (lf 3375457) (lf 1099005862830047336) (lf 3375457) (lf 3375457))) (node (node (lf 131403384971431) (lf 86871888494622) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 7896026213243641315372) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 85222217662476) (lf 140204444672183) (lf 140204444672183)) (node (lf 107213927710764) (lf 91262686642188) (lf 107213927710764) (lf 107213927710764))))) (node (node (node (node (lf 1597573) (lf 10469769251) (lf 140753998102542) (lf 1597573)) (node (lf 1466419) (lf 94568469594156) (lf 1466419) (lf 1466419)) (node (lf 16644776150) (lf 963864885774172204) (lf 16644776150) (lf 16644776150)) (node (lf 13872496543863466164312) (lf 85222217662478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147925139) (lf 963862690173468712) (lf 140748628820006) (lf 12147925139)) (node (lf 136902151184565) (lf 139648446742624) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892515) (lf 9371765743541136310324) (lf 1892515) (lf 1892515)) (node (lf 141304358969537) (lf 1107975678689460260) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1400995) (lf 864791188510081078) (lf 9076861052532334362712) (lf 1400995)) (node (lf 12953575599) (lf 9150449838557864919070) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425576) (lf 963875879145504832) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309873) (lf 1130522266879852612) (lf 3309873) (lf 3309873))) (node (node (lf 1044936279962468516) (lf 139646433067075) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153036) (lf 7896071247040891846696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329415221) (lf 9372062999808240975958) (lf 68727329415221) (lf 68727329415221)) (node (lf 3162479) (lf 17179967496) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 9076545764274534137878) (lf 4630683653)) (node (lf 99517816152213) (lf 1135002774078980142) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 810743597954924590) (lf 1827019) (lf 1827019)) (node (lf 141303956283577) (lf 134150821412878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 47830836371475) (lf 94568939356204) (lf 127555697705008) (lf 47830836371475)) (node (lf 417835) (lf 9297915704756752678942) (lf 417835) (lf 417835)) (node (lf 6778560549) (lf 1144013269854945332) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 1130533259983028262) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 105564055633984) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575609) (lf 963857189192777758) (lf 12953575609) (lf 12953575609)) (node (lf 68727060930637) (lf 9371909865326282195008) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 1130531063107223622) (lf 3440961) (lf 3440961))) (node (node (lf 26941055082509) (lf 138546787385411) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352149) (lf 963862686750916648) (lf 14564352149) (lf 14564352149)) (node (lf 16980582645) (lf 137998775795720) (lf 16980582645) (lf 16980582645)) (node (lf 3449251) (lf 12348424200) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 86866250719262) (lf 8707836062781040951318) (lf 4765048839)) (node (lf 65424633159703) (lf 100066028027958) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 864786793483468846) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 1071941933398343700) (lf 2056435) (lf 2056435))) (node (node (lf 5972877333) (lf 864786790262095907) (lf 1108016358136594480) (lf 5972877333)) (node (lf 2056347) (lf 7084333437505344225310) (lf 2056347) (lf 2056347)) (node (lf 7986864231) (lf 864791188845625398) (lf 7986864231) (lf 7986864231)) (node (lf 3260687) (lf 127553751547952) (lf 3260687) (lf 3260687))) (node (node (lf 127005338443943) (lf 1135012667535679552) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 7084324435803647606824) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129856929839) (lf 1117010363385823304) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391821) (lf 1071975468972752984) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 1144052852273938499) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 783720900679024684) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 129752774836232) (lf 69826975260759) (lf 69826975260759)) (node (lf 3473791) (lf 1062958370958917640) (lf 3473791) (lf 3473791)))) (node (node (node (lf 25840603750411) (lf 1116979577060089886) (lf 972878685588357156) (lf 25840603750411)) (node (lf 105015642742935) (lf 138548935098440) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818524) (lf 9371909855430677545006) (lf 193520556818524) (lf 193520556818524)) (node (lf 2089087) (lf 1071941933532561430) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 1144009973803499566) (lf 140753461772398) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 9297969747952281223198) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 100063074943030) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 118759605100632) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663433) (lf 138551552344136) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 6715425583125804515368) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 7516979276) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490145) (lf 140753058881640) (lf 3490145) (lf 3490145))) (node (node (lf 130854635823274) (lf 774711505353801768) (lf 130854635823274) (lf 130854635823274)) (node (lf 8191327264458147414166) (lf 9297978762848117375020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 12349300748) (lf 140204310421719) (lf 140204310421719)) (node (lf 98966515908643) (lf 1108015258624950284) (lf 98966515908643) (lf 98966515908643))))) (node (node (node (node (lf 1335435) (lf 10940022896) (lf 747678905225494548) (lf 1335435)) (node (lf 12148170899) (lf 1116987276057837612) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 94565516967980) (lf 761883) (lf 761883)) (node (lf 1693419988130267224) (lf 12349300750) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12147925125) (lf 92369916395560) (lf 140749837746214) (lf 12147925125)) (node (lf 1116998273120780468) (lf 1135043456009207928) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 864790092018352180) (lf 1990851) (lf 1990851)) (node (lf 1157564759124410560) (lf 91269867372582) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 29139809902597) (lf 100066497658934) (lf 9076870070726705397868) (lf 29139809902597)) (node (lf 12819292319) (lf 86867861635102) (lf 12819292319) (lf 12819292319)) (node (lf 136355080077480) (lf 1135012667535720512) (lf 136355080077480) (lf 136355080077480)) (node (lf 3359031) (lf 1130533261996294212) (lf 3359031) (lf 3359031))) (node (node (lf 3154485291) (lf 117660831187030) (lf 3154485291) (lf 3154485291)) (node (lf 1958087) (lf 963862685005971496) (lf 1958087) (lf 1958087)) (node (lf 13724936103172250681444) (lf 1144050653250650208) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408241) (lf 130849265795080) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 783713201077731358) (lf 1044917583901753366) (lf 13221798021)) (node (lf 103915996881045) (lf 98966516105268) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 7084369475098456277038) (lf 2056403) (lf 2056403)) (node (lf 141303956185305) (lf 698140415546802196) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118209782145171) (lf 94564442988588) (lf 135252279214128) (lf 118209782145171)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 9298122882434240004148) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 1130538757541249062) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 963875884313002048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559293) (lf 86868935573534) (lf 17248559293) (lf 17248559293)) (node (lf 68726792233005) (lf 1144019866924875840) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651620) (lf 139651063988320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836757) (lf 1116985074618466344) (lf 14832836757) (lf 14832836757)) (node (lf 16712114357) (lf 10402267144) (lf 16712114357) (lf 16712114357)) (node (lf 3219847) (lf 108863999754248) (lf 3219847) (lf 3219847)))) (node (node (node (lf 108862792450183) (lf 107212987531294) (lf 747687701318516772) (lf 108862792450183)) (node (lf 11437512780695877238806) (lf 105563585839168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604055) (lf 95663954657326) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347548) (lf 82466593529878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 153937533648916) (lf 95668450951214) (lf 140753998102576) (lf 153937533648916)) (node (lf 4362575917) (lf 783713203023888414) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 864791191529979958) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 130852286480432) (lf 3424537) (lf 3424537))) (node (node (lf 100617059360903) (lf 1144021520621748288) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369543813) (lf 774711501327269928) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324271) (lf 139646433230920) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408215) (lf 1130538760896692312) (lf 3408215) (lf 3408215))) (node (node (lf 26941189316623) (lf 783713207050420254) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366625961301253300994070) (lf 810742496027377708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 134150821412872) (lf 69826975031351) (lf 69826975031351)) (node (lf 13087146019) (lf 140751984590856) (lf 13087146019) (lf 13087146019)))) (node (node (node (lf 1204243) (lf 1144003926154002462) (lf 1107986674409717796) (lf 1204243)) (node (lf 9076653869361651925158) (lf 10469900364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 1144009971320225838) (lf 942181) (lf 942181)) (node (lf 14093884496544365527102) (lf 137999715532836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302685) (lf 107214463893556) (lf 8560181070686570725444) (lf 1302685)) (node (lf 1564735) (lf 819741998700740638) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 963870382258569270) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 129754721378412) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128485) (lf 117660831105100) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 810740298346299432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662171696) (lf 136347495825484) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3195235) (lf 1130534364192292972) (lf 3195235) (lf 3195235))) (node (node (lf 35737416622125) (lf 92369446338600) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 864785692898099244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 138001997414412) (lf 140204310192311) (lf 140204310192311)) (node (lf 107214598799414) (lf 91262686642190) (lf 107214598799414) (lf 107214598799414)))))) (node (node (node (node (node (lf 286727) (lf 13087506504) (lf 129754720993294) (lf 286727)) (node (lf 35737416605737) (lf 1134999475544096808) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401673) (lf 1135001672419442732) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 130852286480396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 1153051257985663012) (lf 12013723795)) (node (lf 106115288719541) (lf 117658214072406) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 7084369478396991160372) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 1130512369127571492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 107214464090164) (lf 9076861041537218084932) (lf 1335331)) (node (lf 4228309039) (lf 9297978755151535980574) (lf 4228309039) (lf 4228309039)) (node (lf 108807456308923179341512744) (lf 1135007169977778230) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457325) (lf 135252279214107) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335525) (lf 10939662412) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 7084369471799921393704) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 117655261151318) (lf 7986896979) (lf 7986896979)) (node (lf 3178857) (lf 1099009161364930670) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 138549405122684) (lf 140749837598740) (lf 872488965)) (node (lf 29140480991253) (lf 864786796436258862) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 9372062976718496792620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956299993) (lf 118757658394638) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5838659603) (lf 783720904101576748) (lf 8781713119864653971494) (lf 5838659603)) (node (lf 499763) (lf 6641584558137745408030) (lf 499763) (lf 499763)) (node (lf 7852597349) (lf 1116991671688036404) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1130511269750145062) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 1116992771199623222) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 963857187447865374) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 1116998268757835840) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 1107993270875504708) (lf 3391803) (lf 3391803))) (node (node (lf 11611234443) (lf 1144031966183538774) (lf 11611234443) (lf 11611234443)) (node (lf 12470512451469747699730) (lf 1144006672785145896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028083) (lf 9372081032898448162936) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309941) (lf 90163174998024) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617319431) (lf 878300893987373086) (lf 891813891356016662) (lf 2617319431)) (node (lf 9002839869819446395028) (lf 1135006072613863476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 9150404811357684154414) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 882790749048438804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 819742003734659206) (lf 1135001675037114412) (lf 1071975465952673840) (lf 819742003734659206)) (node (lf 1564827) (lf 774706003769131038) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 1144013269855109172) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 16845832240) (lf 3326217) (lf 3326217))) (node (node (lf 30239321546759) (lf 105559559266368) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 1134993975838375966) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 9372081002112122585152) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293509) (lf 140750777180230) (lf 3293509) (lf 3293509))) (node (node (lf 130304812884133) (lf 139648916504688) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269854691524) (lf 1144006672785473576) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9298276040563618513076) (lf 138001863180296) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3473789) (lf 891820483057057800) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1006739467) (lf 89620801650718) (lf 891802890870849572) (lf 1006739467)) (node (lf 105015777091735) (lf 1116998271174115392) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038111) (lf 1116988373153185838) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 138001058545686) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 95668451147822) (lf 140750777417798) (lf 1302683)) (node (lf 12953559221) (lf 6715425577628246376478) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 100062001168438) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 138005219033136) (lf 3473695) (lf 3473695))) (node (node (lf 8486285992611741450374) (lf 6443040835) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 7084333443002902364200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718439) (lf 1144050653250650184) (lf 17114718439) (lf 17114718439)) (node (lf 3359067) (lf 1130533264412213352) (lf 3359067) (lf 3359067))) (node (node (lf 61026049777679) (lf 86871888199710) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 9297969755648862617644) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775538359) (lf 17181925384) (lf 136905775538359) (lf 136905775538359)) (node (lf 92369916756008) (lf 90163174998028) (lf 92369916756008) (lf 92369916756008))))) (node (node (node (node (lf 1138821) (lf 117658684194902) (lf 1108015258624950286) (lf 1138821)) (node (lf 11215908654132681343016) (lf 819749700650844204) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120901705) (lf 1116987273641558060) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 17181138956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3556941829) (lf 864783498371137576) (lf 1044926379994775590) (lf 3556941829)) (node (lf 136902151184567) (lf 10469900384) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 819754095744565300) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1062939682415673380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 1135006070465912884) (lf 1153049061244076102) (lf 417827)) (node (lf 8523341871) (lf 7896071241543333707806) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915945) (lf 9298276005921082507318) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 891820488761327684) (lf 3178801) (lf 3178801))) (node (node (lf 101166412513444) (lf 138546787221571) (lf 101166412513444) (lf 101166412513444)) (node (lf 15772246155) (lf 9297978760649094119464) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 1117010363386036310) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 140754334679156) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 139648446742595) (lf 9076536757075279380502) (lf 2483134469)) (node (lf 11363716799950764785700) (lf 95667981385774) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2056413) (lf 810743595539005486) (lf 2056413) (lf 2056413)) (node (lf 136905775325369) (lf 138004547862542) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838659591) (lf 864785697394393132) (lf 9076897053841562697766) (lf 5838659591)) (node (lf 516147) (lf 756691605259616286) (lf 516147) (lf 516147)) (node (lf 7315693605) (lf 98963563315252) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1044926383417786406) (lf 3293443) (lf 3293443))) (node (node (lf 125906229469349) (lf 105564055601216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702576) (lf 1134993975838081054) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129722712141) (lf 963875880890449984) (lf 62129722712141) (lf 62129722712141)) (node (lf 3350935) (lf 972886381565771846) (lf 3350935) (lf 3350935))) (node (node (lf 8633859947400709554314) (lf 136350381572192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 1116985074618302504) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 16844439560) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309943) (lf 101166210138120) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4764852231) (lf 864780749256523806) (lf 1098979474215436310) (lf 4764852231)) (node (lf 65424633258023) (lf 100066027733046) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072797) (lf 864786791067549742) (lf 2072797) (lf 2072797)) (node (lf 1007723) (lf 1044920335634071572) (lf 1007723) (lf 1007723))) (node (node (lf 963870386419851398) (lf 810743601377476654) (lf 1108015258624950320) (lf 963870386419851398)) (node (lf 2056371) (lf 9371720695450234617886) (lf 2056371) (lf 2056371)) (node (lf 7986815079) (lf 9298276004821570879540) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 138001997414448) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 138554371768492) (lf 139646433067080) (lf 138554371768492) (lf 138554371768492)) (node (lf 3227975) (lf 1130531064315183192) (lf 3227975) (lf 3227975))) (node (node (lf 129754989961386) (lf 1144050655733727352) (lf 129754989961386) (lf 129754989961386)) (node (lf 1098999269451923604) (lf 783720898263105580) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 69827109511255) (lf 138003205521416) (lf 69827109511255) (lf 69827109511255)) (node (lf 3383707) (lf 140750642249736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217674757) (lf 86868935335966) (lf 1071946878650023972) (lf 42334217674757)) (node (lf 135802102669463) (lf 10469769288) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 963865985285799982) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345000124) (lf 1044920335768289302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 1116988376039227438) (lf 1099008063799459948) (lf 1302559)) (node (lf 12685058221) (lf 810734800788160542) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 1144014369366540342) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 138001864130628) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 136347495497795) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036103) (lf 783718701655769128) (lf 14430036103) (lf 14430036103)) (node (lf 1144045712696983726) (lf 1117010363385823308) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408225) (lf 1130537662458789992) (lf 3408225) (lf 3408225))) (node (node (lf 104465350082726) (lf 1116979579476443166) (lf 104465350082726) (lf 104465350082726)) (node (lf 135804250415255) (lf 819749696624312364) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775440087) (lf 90170355646476) (lf 136905775440087) (lf 136905775440087)) (node (lf 95668451639342) (lf 134148203610124) (lf 95668451639342) (lf 95668451639342))))) (node (node (node (node (lf 1204359) (lf 10940022880) (lf 675621311187435540) (lf 1204359)) (node (lf 3691421747) (lf 963864888726962220) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 9150548925446248644652) (lf 778333) (lf 778333)) (node (lf 1693419988264583272) (lf 90170355646478) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99516339626117) (lf 963877533915988008) (lf 972878685722574886) (lf 99516339626117)) (node (lf 136901614280873) (lf 136349911810160) (lf 136901614280873) (lf 136901614280873)) (node (lf 1990891) (lf 864790089602433076) (lf 1990891) (lf 1990891)) (node (lf 141304224751809) (lf 140748495478820) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1466531) (lf 878307492667850806) (lf 1153052360986968152) (lf 1466531)) (node (lf 12953575583) (lf 9298023791147809767454) (lf 12953575583) (lf 12953575583)) (node (lf 128108541542568) (lf 105559559307328) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375413) (lf 1044942876092203076) (lf 3375413) (lf 3375413))) (node (node (lf 127555698237606) (lf 139651063988300) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663175) (lf 864783493874843688) (lf 1663175) (lf 1663175)) (node (lf 68727597867061) (lf 136347495825504) (lf 68727597867061) (lf 68727597867061)) (node (lf 3285391) (lf 90162369511432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 774706001822973982) (lf 1153012774138593302) (lf 4630814725)) (node (lf 101716973625493) (lf 1144009973333737518) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 9150395804158429397038) (lf 2056415) (lf 2056415)) (node (lf 136905641238745) (lf 138005084798990) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447049751) (lf 94563100811308) (lf 129754720993328) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 9371702681051725103134) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906709733) (lf 963869282746941492) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 1071947981182058534) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 105558217089088) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744825) (lf 9150548917749667250206) (lf 141300197744825) (lf 141300197744825)) (node (lf 68727060930605) (lf 105560633245760) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1062958374113345606) (lf 3473729) (lf 3473729))) (node (node (lf 59926672416805) (lf 138551552344160) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443400341) (lf 9150548923247225389096) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028021) (lf 90170355646472) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506553) (lf 118753161773064) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208417415) (lf 86866250981406) (lf 1153040261929697302) (lf 11208417415)) (node (lf 11437260579116744491030) (lf 1116992773615976502) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338135) (lf 9150449847353957941294) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 140754333892628) (lf 2056427) (lf 2056427))) (node (node (lf 5972877321) (lf 864786796906020910) (lf 140753461166128) (lf 5972877321)) (node (lf 9224227824150015983770) (lf 783713201413275678) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927751) (lf 864791189114060854) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 138004279394352) (lf 3293455) (lf 3293455))) (node (node (lf 100616656707719) (lf 1135014321366990912) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 774711499716657192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 7516979272) (lf 69826572574823) (lf 69826572574823)) (node (lf 3490125) (lf 1130534362850115672) (lf 3490125) (lf 3490125))) (node (node (lf 26941189349415) (lf 1144052856904466556) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 9371729710346070769708) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 138004547862536) (lf 69826975260727) (lf 69826975260727)) (node (lf 3506559) (lf 140750776483848) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9961448981879698046982) (lf 1134996726899245086) (lf 1044936279626416164) (lf 9961448981879698046982)) (node (lf 135802505322663) (lf 139648446742600) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818520) (lf 95665028595758) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529118) (lf 140754333909014) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 1144021519413788718) (lf 140753864425588) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 1116992771199696950) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 138003206307928) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128487) (lf 139648916504648) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 7084360464600666636328) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722695729) (lf 136347495694412) (lf 62129722695729) (lf 62129722695729)) (node (lf 3514795) (lf 140754334580840) (lf 3514795) (lf 3514795))) (node (node (lf 130854635823270) (lf 783718704608559144) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798002144061571222) (lf 9371765739143089799212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 16845832204) (lf 140204310421687) (lf 140204310421687)) (node (lf 107214464581684) (lf 140747554865166) (lf 107214464581684) (lf 107214464581684))))) (node (node (node (node (lf 1335443) (lf 10469900355) (lf 101165002260500) (lf 1335443)) (node (lf 16308936883) (lf 1135001674567352364) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 1116987273641721900) (lf 778315) (lf 778315)) (node (lf 141303956300021) (lf 16845832206) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 810733704834072708) (lf 107213658914856) (lf 8560262118987189125158) (lf 810733704834072708)) (node (lf 1116994424628740264) (lf 1144050655263965304) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1990819) (lf 9150449850652492824628) (lf 1990819) (lf 1990819)) (node (lf 141304291885248) (lf 137999849750566) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 29140078338053) (lf 100062001127478) (lf 1153052362329145452) (lf 29140078338053)) (node (lf 17114325175) (lf 86868935376926) (lf 17114325175) (lf 17114325175)) (node (lf 7449976939) (lf 1144019866924679232) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 1071964473856475204) (lf 3408183) (lf 3408183))) (node (node (lf 3020251147) (lf 117660831318102) (lf 3020251147) (lf 3020251147)) (node (lf 1958111) (lf 92365419773992) (lf 1958111) (lf 1958111)) (node (lf 13724936103172250681396) (lf 1144052852273938528) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3457393) (lf 81367081844744) (lf 3457393) (lf 3457393)))) (node (node (node (lf 107763146588293) (lf 878297595452440606) (lf 1062931982679670806) (lf 107763146588293)) (node (lf 134702322458773) (lf 963869286773473332) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 819750794525327406) (lf 1728667) (lf 1728667)) (node (lf 141303956185273) (lf 738675560972320788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 100615985488007) (lf 107213927219244) (lf 17181376560) (lf 100615985488007)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 16443613413) (lf 9371909858729212428340) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 140748629696550) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 1116979577060327454) (lf 17248559289) (lf 17248559289)) (node (lf 110016382146554406048989228) (lf 1116998268758130752) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178821) (lf 1098987171132375110) (lf 3178821) (lf 3178821))) (node (node (lf 90673421184014633310388236) (lf 136347495825443) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16443449541) (lf 1134999473396383784) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 16844718088) (lf 16980549861) (lf 16980549861)) (node (lf 3375485) (lf 118759604551688) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2751537159) (lf 963859941058854942) (lf 828753601907441700) (lf 2751537159)) (node (lf 11437512784544503480342) (lf 105563585871936) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376054815) (lf 95665028399150) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347516) (lf 85222217875478) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 153937533648904) (lf 95662344003630) (lf 891820490707484740) (lf 153937533648904)) (node (lf 8389140541) (lf 783713204097630238) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 9150449851752004452406) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 138004682096688) (lf 3473689) (lf 3473689))) (node (node (lf 127005875364007) (lf 13086851144) (lf 127005875364007) (lf 127005875364007)) (node (lf 125357547602052) (lf 774711502401011752) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503521126143666995246) (lf 136347495825480) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3424599) (lf 140751985139800) (lf 3424599) (lf 3424599))) (node (node (lf 61026184060967) (lf 810734804814692382) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151126) (lf 7896017206044386557996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113038991888536552793096246) (lf 138005084798984) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 136350381572163) (lf 140753058463752) (lf 136350381572163) (lf 136350381572163)))) (node (node (node (lf 1543675923) (lf 1144001175226966046) (lf 140749837729828) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 136349911810124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843843) (lf 1116988373153480750) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 101166076878884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953313437) (lf 98961147322420) (lf 1153030369411907652) (lf 12953313437)) (node (lf 4362592311) (lf 7896026205547059920926) (lf 4362592311) (lf 4362592311)) (node (lf 62129453998121) (lf 9150548930943806783542) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 138004548485228) (lf 3326247) (lf 3326247))) (node (node (lf 57727112224777) (lf 10939531340) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 810740299420041256) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657386792662138928) (lf 138546787516492) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3228003) (lf 1099008061853302892) (lf 3228003) (lf 3228003))) (node (node (lf 62125695688749) (lf 963862689703706664) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 864785693971841068) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 118757658394636) (lf 135805189939383) (lf 135805189939383)) (node (lf 105564056289344) (lf 972868784883023886) (lf 105564056289344) (lf 105564056289344)))))) (node (node (node (node (node (lf 286731) (lf 10940022860) (lf 17181376526) (lf 286731)) (node (lf 62125695672361) (lf 1144006674798854184) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901719) (lf 963864884029259820) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 138004682096652) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7748434236364146507923) (lf 810740302842593320) (lf 9076897052742051069988) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 1117010365802020950) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990885) (lf 819754093328646196) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106302) (lf 972867689868099620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 98966986162228) (lf 1153051260133146692) (lf 303139)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 108807751456828358694338600) (lf 1144014369366736950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 138005219573878) (lf 3359023) (lf 3359023))) (node (node (lf 128104447402149) (lf 7516815427) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181279307) (lf 819747495990444072) (lf 7181279307) (lf 7181279307)) (node (lf 16577896691) (lf 1117010363385905238) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 1130537662861443182) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 138548935098435) (lf 9076861015148939018260) (lf 1409359877)) (node (lf 64324987412517) (lf 95667981189166) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 9372080991117006307372) (lf 1827037) (lf 1827037)) (node (lf 141303956299961) (lf 127553751547918) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080563207) (lf 878297596391964716) (lf 9076861025044543668262) (lf 2080563207)) (node (lf 499755) (lf 6715371534432717832222) (lf 499755) (lf 499755)) (node (lf 7047258181) (lf 1135006070465953844) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 891803996086911014) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 1135007172595253302) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 86867861667870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943787) (lf 1135012667535753280) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 1130538759554515012) (lf 3440955) (lf 3440955))) (node (node (lf 15772000427) (lf 10939662432) (lf 15772000427) (lf 15772000427)) (node (lf 1761491) (lf 963862685006004264) (lf 1761491) (lf 1761491)) (node (lf 16712114419) (lf 10401972232) (lf 16712114419) (lf 16712114419)) (node (lf 3211639) (lf 101166075904008) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4764803079) (lf 819744752982736926) (lf 972878684648833046) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 1144013271868620852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 9297978763947629002798) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 891797948303196180) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 963857191810515078) (lf 1135014320024813612) (lf 140751984590896) (lf 963857191810515078)) (node (lf 2056383) (lf 774706004842872862) (lf 2056383) (lf 2056383)) (node (lf 15369543845) (lf 1116991671688364084) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 107762541953072) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 107215269396544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 1144001175227334686) (lf 680003) (lf 680003)) (node (lf 130307833233580) (lf 117653516157000) (lf 130307833233580) (lf 130307833233580)) (node (lf 3342661) (lf 140750776918086) (lf 3342661) (lf 3342661))) (node (node (lf 103365704237220) (lf 139651063988336) (lf 103365704237220) (lf 103365704237220)) (node (lf 990910679371776148) (lf 6641611587432091074604) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023543) (lf 108862053597192) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 972885277557686280) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13624500363) (lf 86867861594142) (lf 972867685371478052) (lf 13624500363)) (node (lf 135802505339063) (lf 1135012669683630144) (lf 135802505339063) (lf 135802505339063)) (node (lf 2089183) (lf 1135002771931103278) (lf 2089183) (lf 2089183)) (node (lf 141304224653533) (lf 882790749182656534) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 107214061436974) (lf 140751985377368) (lf 1269907)) (node (lf 12953559213) (lf 7084360459103108497438) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 100063074910262) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 17181138992) (lf 3490079) (lf 3490079))) (node (node (lf 8486322021408760414342) (lf 10939662408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 783718698971414568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 1144052852273938504) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391835) (lf 1071984265065775208) (lf 3391835) (lf 3391835))) (node (node (lf 91277957943850287122169894) (lf 963857192145567774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881943) (lf 7084369473998944649260) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204444672231) (lf 10401988620) (lf 140204444672231) (lf 140204444672231)) (node (lf 94568940011564) (lf 1098968476816801804) (lf 94568940011564) (lf 94568940011564))))) (node (node (node (node (lf 1204357) (lf 117658213859395) (lf 140753326931982) (lf 1204357)) (node (lf 11216124826914795126824) (lf 864785696924631084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12691900407449987498056) (lf 1135001672419475500) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440295513) (lf 17181925388) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516339626131) (lf 92369916067880) (lf 1098969576328527910) (lf 99516339626131)) (node (lf 136901614297257) (lf 136349911810144) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 9150404814656219037748) (lf 1990887) (lf 1990887)) (node (lf 141304359002361) (lf 1071946881670430756) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351843) (lf 1144013272338382900) (lf 9076861042636729712710) (lf 1351843)) (node (lf 8523341855) (lf 864777996316704798) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 9372080996614564446262) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211569) (lf 1130512371275055172) (lf 3211569) (lf 3211569))) (node (node (lf 1044936279962468516) (lf 138551552344140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 9371765736944066543656) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1135024762163953750) (lf 2007157) (lf 2007157)) (node (lf 3359083) (lf 140754334695542) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 139651064234110) (lf 1153011674626949142) (lf 4630618117)) (node (lf 11363716799950764785684) (lf 95667981516846) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810587) (lf 7896017207143898185774) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 130852286480398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 878307491996762156) (lf 108863999754288) (lf 5838921751)) (node (lf 516123) (lf 756691606333358110) (lf 516123) (lf 516123)) (node (lf 7852564549) (lf 1116991671688069172) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1130531060959739942) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 105557948653632) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028272) (lf 1144001175227039774) (lf 175926223028272) (lf 175926223028272)) (node (lf 68726792478797) (lf 9150548936441364922432) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 1130522267014070342) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 136347495694403) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1134999473396219944) (lf 14564352197) (lf 14564352197)) (node (lf 16443662517) (lf 85222083428360) (lf 16443662517) (lf 16443662517)) (node (lf 3375481) (lf 972868784883023880) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617434119) (lf 864777994370547742) (lf 1107986673470193686) (lf 2617434119)) (node (lf 65424633258007) (lf 963870386285101110) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810589) (lf 7896071250339426730030) (lf 1810589) (lf 1810589)) (node (lf 2072827) (lf 1130531059751780372) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 140753326932016) (lf 7896026205551422750854)) (node (lf 1400987) (lf 6641611579735509680158) (lf 1400987) (lf 1400987)) (node (lf 7047274567) (lf 9372062981116543303732) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 118757658394672) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 1116998268757762112) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 117654187327560) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 1062968269717995608) (lf 3293511) (lf 3293511))) (node (node (lf 1062952877763674276) (lf 1144050653250650179) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269854576788) (lf 7895990184446622285868) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69827109511223) (lf 127553751547912) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408255) (lf 972886377069330440) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1206988890263601156) (lf 107212987826206) (lf 1098968476816900132) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 10469900360) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348696) (lf 9150548926545760272430) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513899808129212) (lf 1130531059885998102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551816850382935736334) (lf 1135002774548742190) (lf 1108015263054217324) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 810734801861902366) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 963870381587398710) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 108864000450630) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 136352529055816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9297942731852075089960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946281) (lf 1135024762163740748) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440993) (lf 1108013062084804712) (lf 3440993) (lf 3440993))) (node (node (lf 1071961176664260774) (lf 1134993977985957918) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 819749697698054188) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 91269867290636) (lf 136905775440055) (lf 136905775440055)) (node (lf 95667981148206) (lf 17181376524) (lf 95667981148206) (lf 95667981148206))))) (node (node (node (node (lf 1335431) (lf 10469769283) (lf 828744804740546580) (lf 1335431)) (node (lf 7717953587) (lf 94568469757996) (lf 7717953587) (lf 7717953587)) (node (lf 761939) (lf 9298122878036193493036) (lf 761939) (lf 761939)) (node (lf 1693419988264583256) (lf 91269867290638) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 92369916264488) (lf 1044936279760633894) (lf 10537312389)) (node (lf 136902151184553) (lf 138548935098480) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925315) (lf 7896071253637961613364) (lf 1925315) (lf 1925315)) (node (lf 141304291885304) (lf 140754334023716) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1351717) (lf 963870386754863158) (lf 9076861061328427384936) (lf 1351717)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 1117020816129425576) (lf 105560633049152) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391797) (lf 1130531062973005892) (lf 3391797) (lf 3391797))) (node (node (lf 127555698237604) (lf 117658683703382) (lf 127555698237604) (lf 127555698237604)) (node (lf 1958091) (lf 9150449844055423057960) (lf 1958091) (lf 1958091)) (node (lf 66528306044981) (lf 138546787516512) (lf 66528306044981) (lf 66528306044981)) (node (lf 3342703) (lf 91262015356936) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 878296495940796446) (lf 101165136478230) (lf 11074183301)) (node (lf 134702591025317) (lf 819754098697355316) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 9297969756748374245422) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 135250333057038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615985488019) (lf 107213927055404) (lf 130854232637488) (lf 100615985488019)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 963869283820683316) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 1130534359494672422) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 107215269232704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559295) (lf 9298122870339612098590) (lf 17248559295) (lf 17248559295)) (node (lf 62129722466349) (lf 1116998268757999680) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 1130533262130511942) (lf 3506497) (lf 3506497))) (node (node (lf 59926672416781) (lf 139648916504672) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832836805) (lf 9298122875837170237480) (lf 14832836805) (lf 14832836805)) (node (lf 16712114405) (lf 91269867290632) (lf 16712114405) (lf 16712114405)) (node (lf 3539321) (lf 127550328537096) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355901063) (lf 107212987498526) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 11437512784544503578662) (lf 1135007172125491254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523620447) (lf 9298023799943902789678) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 738675561106538518) (lf 2072701) (lf 2072701))) (node (node (lf 5972860937) (lf 878307492130979886) (lf 1108019656671526960) (lf 5972860937)) (node (lf 1548349) (lf 783713201681711134) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 7896071254737473241142) (lf 7449927719) (lf 7449927719)) (node (lf 3326223) (lf 129752774836272) (lf 3326223) (lf 3326223))) (node (node (lf 127005875314855) (lf 1144019869408149568) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940559313576148996) (lf 774711499985092648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 136347495694408) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342675) (lf 1130537661385048152) (lf 3342675) (lf 3342675))) (node (node (lf 26941189349391) (lf 756691609286148126) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254295) (lf 6715425585324827770924) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162455) (lf 130852286480392) (lf 69826975162455) (lf 69826975162455)) (node (lf 3539327) (lf 1044953867785797640) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1215988393071165446) (lf 1134993975838007326) (lf 1062950678135930916) (lf 1215988393071165446)) (node (lf 135801968320663) (lf 117658213859404) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556802136) (lf 1116988373153349678) (lf 193520556802136) (lf 193520556802136)) (node (lf 14093884496544902529086) (lf 747687708499165220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095703) (lf 819754099167117364) (lf 140753998643318) (lf 12819095703)) (node (lf 16980091037) (lf 7084369466302363254814) (lf 16980091037) (lf 16980091037)) (node (lf 62129454227497) (lf 1135007169977614390) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211559) (lf 127555698122856) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 139651063988296) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 810740296735686696) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792662171752) (lf 138546787385420) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539297) (lf 1071986461069115419) (lf 3539297) (lf 3539297))) (node (node (lf 1071961176664260774) (lf 810740302372831272) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 864785691555921964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 107762541953036) (lf 140204310323415) (lf 140204310323415)) (node (lf 100066498150454) (lf 90163174998030) (lf 100066498150454) (lf 100066498150454))))) (node (node (node (node (lf 1597587) (lf 13087506544) (lf 972858889278455828) (lf 1597587)) (node (lf 16308953267) (lf 1144008873822109740) (lf 16308953267) (lf 16308953267)) (node (lf 1007711) (lf 1135001672419639340) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 107762541953038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 1116985077504344104) (lf 8781623047872106397734) (lf 1237015)) (node (lf 1116998273120780456) (lf 1144052854287220860) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8929278100447367282850) (lf 9371810779537410097204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304291852480) (lf 101166211096614) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 88255274378863047984037892) (lf 107214598307894) (lf 9076897092324469669996) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 1116979577060130846) (lf 12819226783) (lf 12819226783)) (node (lf 109412288176133265261412394) (lf 963875879145537600) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424567) (lf 1130534361507938372) (lf 3424567) (lf 3424567))) (node (node (lf 7181017131) (lf 1135024762163740739) (lf 7181017131) (lf 7181017131)) (node (lf 16040681671) (lf 92366493515816) (lf 16040681671) (lf 16040681671)) (node (lf 13724918087124272316468) (lf 1135043453861691504) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3482023) (lf 101165002031112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 810734797835231262) (lf 1098960780235505686) (lf 1105927)) (node (lf 6936804533563976614036) (lf 98966516269108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 7896026214343152943150) (lf 2056395) (lf 2056395)) (node (lf 141303956054201) (lf 85222083657748) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118208171532423) (lf 94568939651116) (lf 140750642249776) (lf 118208171532423)) (node (lf 2056381) (lf 774706002158518302) (lf 2056381) (lf 2056381)) (node (lf 15906676933) (lf 98963563479092) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 140754334040102) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 963877535526600768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1134993975838244894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639725) (lf 1135012667536048192) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 1130537660177088582) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238059478307651596) (lf 136350381572208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564237461) (lf 1144006672785342504) (lf 14564237461) (lf 14564237461)) (node (lf 139104664461493) (lf 12349300744) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391869) (lf 127555697704968) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4899020807) (lf 963857187447791646) (lf 1153012775078117412) (lf 4899020807)) (node (lf 93696104730988573316399126) (lf 963875883843240000) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523603999) (lf 1116988373153153070) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675216444) (lf 82471626866710) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 153937533632520) (lf 95662612439086) (lf 972885284000301124) (lf 153937533632520)) (node (lf 4094074925) (lf 9150368773764572102686) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 9298023804341949300790) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 134150821412912) (lf 3359007) (lf 3359007))) (node (node (lf 127005338427527) (lf 117653516124227) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 9297933724652820332584) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 138546787516488) (lf 17114718443) (lf 17114718443)) (node (lf 3490135) (lf 140751984877656) (lf 3490135) (lf 3490135))) (node (node (lf 61026184060943) (lf 819742004069449758) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215052822) (lf 810742497369554988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113039213249465437307715638) (lf 135250333057032) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (node (lf 89620802142238) (lf 1108015258624950280) (lf 89620802142238) (lf 89620802142238)))) (node (node (node (lf 5570224147) (lf 1144021518340046878) (lf 1153040262869221412) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 138548935098444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843811) (lf 9298276001523035996206) (lf 843811) (lf 843811)) (node (lf 141304358953199) (lf 138001058660388) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1581215) (lf 963869282075574307) (lf 8560262135479863541828) (lf 1581215)) (node (lf 4362592303) (lf 819742000042917918) (lf 4362592303) (lf 4362592303)) (node (lf 66527500509225) (lf 9298122883533751631926) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 130854233006190) (lf 3457321) (lf 3457321))) (node (node (lf 57727649128457) (lf 6443073603) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166948361) (lf 9150395800859894513704) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792527921200) (lf 1135043453861691468) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3260771) (lf 1108015261108060268) (lf 3260771) (lf 3260771))) (node (node (lf 35737416622121) (lf 92369446502440) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 9371810775139363586092) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957968363734) (lf 127553751547916) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 105563585798208) (lf 140748628738062) (lf 105563585798208) (lf 105563585798208)))))))
set_option maxRecDepth 524288 in
private def p36295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470293bc05724ed0ece1d98442a50b0d2c02b83ef06dd471622b91c4a50712bc2cf46cd8f721b3229ec1b709560e3c29e52818dea083a3cbc55d0dfa1cb43cb527f88ce452a391c7cd0e460ad292dc10902e6496a93ec11122e149ee3d48078879f17c413f43cb879610a41e7527985ce071a936c3650e7f01e4368874c8e1b1cfc3dd805324d91bd638686f48a7b147429e527789c6468293ac49109260082928d2510e9d49ce2308442a4e30d041ab526f89aa0d921fcc3f90df91eb602383648ef7178424f4275808e495a138c27104ea0b523a2c7bb0ef612022efc4d9068648e41ec874f0bbe1da43d641678222059a357c6af0e8949b63a59208a4d714842a3526984d6059a933c34124cb00ac1ab526383560b52930c02b2489497e08484dd029546f627291bca4bb009c8fd525b83b6052292cc74f24a2052292bc34309b20f4c1b35255874e0fea929d1730e9548ee3dd923aa4a31da437d47498e921cf21f3c4950ad90d56015835487c70f9c1f18442a49f4924283524d8a0e492e1b29249a3d21e12923c1dd029149161a084af06ad490e36283f98e5a1d441b2436386860d8a1fbc3f708620fe2920c3a707e948fe2c384c3093d48f61a087bb005648ee39f8356809f094c027523989b20f641b342818ed21b0a13fc27f05820a0291bc4b70c6a145a91ac4b70c6e145a027c109009d1ea637c86d18f521b42919c00f00160312918c00b018d013e268804f029548be2c386210c0909262f485eb0191091612482b9048948b6070864b08ae0c3c33c912b01e145c602c9170a3030c848c0522b89721442066c42d084e0c7434440c9819a0054064454d8bd646da2a4c081013912162a684850a911c163cf8704a453133c2835227898e04fa912c27704da063a911c5870b89099e26185c484c7099c13182d4a4430c6413c521f8102031a3c6c72d0f191d263dc874906c9047e083802d0372047a90ec0990485486e328864f0d35181e8ac82d50b160882301c603091e181a8f9c2b523e61ef290cc11102d313bc0b452178626461290ac7d70e570ad439d872aa4270964908c7d10e3f1ecc38f520f8c0217fc13b83f2a41b09b41f946838d060c4c2b643a987521632905c113034a00828fdc04723f5482626e836586860d92378c34300a60d9a2d0c4b10246168437887a38f2a1e8a903c21905a9481615e82cf038d480e08884eb093d48063bc86bc8ddb018c37687bb0d7d1c463d48710a3ff14140a491fd8ef21e12386c7b90e1947ee1a1836523f3018c3a487b90d7947de0d181ec8b13127c3298589088547d626f8512a3e71f3439147bf85fe0ca2359c7bf0d661db423847b18f86185c35ac6b50f6147c616e865ca3df112432d51ed86820d528f5c6eb23d31ee43a451e7820e047a32ec6490cb9196e324865aa3cb1924170865ca3c71b2c37751e1894e0df428351df8b8219b28eec46b06461a2a8e7d1cf08e1476e32884630bf61a228a4c2b1054645228ecc0e1060e02a407851af85fe46ba8ebc5bd0b56127a8eac64b0b9a19d28e9c2e30a7619828e8c473239f0cb48e6c7730eea1cda8e5c64f089a16cc3385135889614cc89a51c9862e1a2a8e3c3dd0d531d74371466f8c9e19b43378587097a127a353c0090d521a9a8e2c4730cf6470e3e5876a8db71ecc36d51c186421a328dfc4bb030e14528dec11104d206240b351bb8ae6132c28451b98952047a8d0c34b234146de18e8686a36b0edc22151b3843e0b528d8c21904f546be16e832ca35b0204065468d8ca21a328d5c349021e00ec01047a58aba1e143c9c7b90f251abe35787a4a35338c47178442a34f131c01d835ca34b1da43a251a38f761bb28d0c3eb06dd020e04182d480d303a4034516da2ce0d5a3b1c7950ec51b7e8b686dea317462c36f519f8a9e07ca35dc6df0d7646763b58472a33713042a35199873607ca8cbd043067a40da8cac65102d213ac277868ca32713bc0b35191822205a28c7c0850189463604080c4a3171f343b54091812e02440105189824e071a8c3c4950b8946160d181f2a30745bc23951818ca2119c2b5868aa2ff04442788168a2fb1a4c3478d38a2f70e9c1e651798e821b2e3d486caa2ef1a443498d7ea2eb193c33751738f761cfa8b8c4f102cd1d663e687588e071f04381516fa2621db28b6c7cd0f791d7e3ba875e8ebb1ad43ae516b8e8a1da4379516985ce455a343c6510d0d459e39f87bb0f0d45962ca82e10cbd458e2908544a2c31c643d987c2a2bf068c0f7451b89c2144228cc5190906146a3cec4e70c011ade35b879ca2bb1f2c3de515b85060b240fb51598226045416a5157834607322bec4fb0af9455617e913aa2a744fc1955151824a0bb40e3514f845e453639887178f821c5a8a5c34d069e110a899d1330afd452629a8660a28f08648a2c1a305da0b528a1c08901b5450632485950652197489fd1310e6144f635d875907b944ee10a8258a2731bac3bcc7b90de91ce6198832e8d731ae439c46a58d4a1de4240470b8f3e1c2a383c7cd0e0d44de1d383c8a26b15ec33091338f3644c63e087bea25f1cbc896c7cd0dbd44ae3ea86e78eea1b9a3e5c7cd0f9544a615c827aa24f0bb40e45125865a0cc63e587cd0e5d0cbe19882a3065d11de0708459060203c223ac477082a11d2891c2fd065d448629482cf0885) (ReplayFast.packedGroup 6 0x3e06866911b1fbe403402081df1f021b3403c80651fe53e0687793311fbe4334020930d22361af40318ff300ca3e04813931501a2443c82b84d5237a46e48534f819fbe3e047bf9335220a0dd41bf910f2226190420983e5072a0eca99ac4b9266700e41ae53319fbe008c01480272106409c997c18b09764cb611a813ca657135c3c75329896e18bc288532389ae00949915327804a47ea992c21904f94c8e0f28063264348040a4530da6224c3488b8fdf219a05cc0bc90a721de420c8de8037263f4c2482b531d81ae444a98dc6410a314c6627193178c82145a98acfdf01a2035c82b927722254c4e03281e500f14c467ef930d222e4c44841817921994c460b58fdf1f023dfc25d813d261e415c97990a702e64332979c05525e54c3e7ef80d121de08d4813530d9fbe05fc866530b89e20592984c0d1204d4c1e1e88412a577012c95d5305805a06cc8f3530387a20da2980c3bf204d4bfe10c831904f94bf617691568e1b12ec09d4033895e00cc38652fba3461e1c2825273874e49ca97ccff3036605ec1be92f4a5ef137c28852f58966479c8b59270a5e7139425d816702ca04f48a3813aa5e3131c09e52ef898e04ea976c46107e11c363869270a5d700d493852e989a205dc0a452e789ba014c0ee919487770c6c13e43b387760eca947c051251d4b960768102a5c70c4419f52e188e21c9c3b6473f809a49bc0ef873ea5bf086411f52dd89de05923c4c5dd0ece1e2296dc21f07514b660d5849e8a13459c284524d899e129c92652d7891a150a96ac46901f14b4e2dd83c4a5a3028435351798956019401781b700e245e48f652cf89a205d48dc52cd89be4b2e25a8512a5930c7416a52c7897e150a962c5870c3a4a5a961d1e924111e0e29087828127024c04352c1857209e23e0c4a70f814afe234831b01f14af60ed8148a2cb13740ed91648013002403c52bb80ca46e60ed91b8a5731e1428152b789c218ac28b52b5806649121b2c36524921422929d07520ba05d483040098da20022285d25306cd142628584790a114ace3c28500a56311ac07c4e859d063a14221515b8632456a957c6ad0df54a9e92884a700664a463c3928da2e649c292dd12d01e1496602581db09a20522928c4a70a0948fe274836ea473494492f5129a2520cfa907c63b082547fe02691d2a32b465490451df897e0d728eac6290c6a163424f51d3a41213740ed9194a37301e43d48148a32b1d4437e8148a2cb49ec0a651498c7648aa89ac4f106dd4486277920e8b43041c2d047cd8c9244d23e0c4d123fd1eee26a92588bbf01442ef47b9822246523d9c65522411eae02a92a68f3f0ddc948479580824a3229ec5710a791e3e022925a8f070d2491f4781868648e23bfc10723711df632491d28eeb11248a447738c9e477a3b4c45b23a903be07080ee81e7038407946638c92198a091c10702450486083812086b30d041ac40f581c203d2078c0e101e10536084814c828f04240a3436786860d9a0a4c109029119de32586768cfb192c33e46798c9619e233ac64b0ce91cee32491648cbf192432f436986860da2330c6490cc119ee325867a86af0df41ab46e98e761ba23aac7750ee51cb63ba87548d631cb435846d78e5a1b5a362c72d0d891ab63b486ac8e9f1da43a746d58ed21b5237fc79f0dfd1c663d987188e4f1f0439346ab8f821aaa3a9c7c10ea5147e3e6851e884b1f34212471b8f9a1c6a3b3c7950f551b263dd86c88d471ee4351451f8f1e147a240c78309011d963c084808eaf1dfc24047298efa1202212c76508491c9e3b38424874b1d5c1d242b58e520ad2392c72705691aae39282b480131aac00446a38d460022356c6ad00111ac63588008a50f12542a2526f809a49ba92fc05324bd09d61bc8274a44f043c91343a98ca60ea208fc4ad023d48260299208a39319448e451a180ae46828dfc4e5237d021e07380868b1b194c2c641ad822606b2342c6510d091a2632886888d1719443454165822205920b1c11102c503ae07180ea827f043c09f413d821e04f209cc10f027104ee087813a82c304440b045298caa14a2336c64f0cd919ae327866a8cd3193c334436f86960dba110c115044104de087813681f3039407c46718c9e19c21aec34906b9464e02a9192a50b119c943524f89da4a128dec0552379476e18e91daa3bb19448ee517f80b245fa8d3c349234d47f616482c304f50d862678343249e0d820e8c3a707e1052e268810923fa052a0e5c1cb05760742956c56f0a014aae032807886af00cc1ab51ff82ea47fa954c5210a85451e18c9146810b021406552a781024a9a37ec72d0df94a9e13b80caa52f139c94b51ff821207742b991fea54b133c1fc52a388c647028fed1fd0a0d464e088827723254a8621c83faa53f11841fa529d822209ac2778162a4d3044493443578682129c1ab528f86864a3a94dc10903ca052291dc7870682129c91d52658682129c93252998212052a92cc10924de079492c52978cfe17fa0b4c055022209dc0b45295899e0d92949c00300c54a462528611245145c60889170a51f0f541b352478212491a1aac341094e0d528b8c26922e14a36268925aa517129c26585730a09492e267924aa4d313bc93446c38f161da43618062a2db0d04015916c8f1b1b143c68504a5131e3436252878ad6)) (q (ReplayFast.packedGroup 6 0x3c3409d81871b863c541bd88b0a80337dc6fc8ded095604ec0b581871b4e37fc01583810aea133c9488504914f039c07488a7114a00829ffc1b51bd94a9e07480e7235637dc01b8da71bd20e049534773889a0bc43b953fd846e04e29fdc4bf097a0f129fcc44922a619829fbc4650be203041fa53f585fa095419593f38e3e1cca9f8c113022207b29f7c09b0b760f2a9f6c0b9017e00829f5c15703214fa60d481f28b7f16b42df849ea7cf115c9a591c308e14f9622a84571a654d2e184934aa7c710e421983f4854f03cc0e0d18b08e106f60e082a703794f863e593bf0a9e0e82950c46125420e829efc5c7013e48b29eec45708b22c5a9edc31506461a7a9ecc2f70cd94f5e0fe90cb8ab2432a9ccc45127314f562b581f0a7a70c840fac5e908c61a220f8c1f5058607c29e8c5e925091df622386b30ef94f3e0a7827ea79b053c9e5d1fd03dd04fe25d813ea7930c8434553a58b2a0b8c29a865d0f861f1438c870527490cc61988678a78f13bc0b153c588921cea9e1c2eb22e94f062ac93bf861e117c33d53bd898204ea1f3c48f07cd4eee2258660a77308e42e253b78c96173c10a92150cf14ed6134805523194ece33e912b01e94ec623391c8a75f0a9412a53ada0e2433c9d5c4c102714ea62f58688a74f1aac38e8254a2c3458411653a5840e04640dd82b304594e8e2ac8676a7430aec15b82b9029e07bc33f827aa73f0854116539d83361ef43e287070e0a1adc0f381bb02e215e29cdc139098a1304338534b88ae4d2a0dfc19b03fa06fa331c53b0896198a9ccc2f722e94e5e225877ca72b0acc0d8822ca72712f493553918a9e19ea9c7c38b00d14e363568764a6d3116c9b4538b860619e23afc75f07b91ed63aa87b4a713068c2b5832103e54e1e092823ea70b139428853838ab219ea9c0c12503194dfe04f827ea69b117c9a6537d8a664dee1949379a27e1982396c72d07214dde12c9211a42219e29bac4fb0c314dce0a08256a6e31c7c371536f89d6058a9b6c7cb0cf542360b7908ca6d7056c0f647b78d721eda9b4c5cd0cf14d9e0e39365898204f2899d1330cb54d8e0928240a6c30e9c1f9535f8b9e08540a186792422095a9aec14304ad4d6e1239359859207229abc2c303914d5629d8a96a6a7457432f43b18762110a9a8c5db0cf14d3e0578258a69b0c249a5c5cf0cf14d261138722a67b0854391533b89ca058a3afc75f0fa91cb639687c6a663131409c531d8f861ad430d531586a20e42988c1c72613069c2a152f1878a497601c91dea23f00dc09b5117813e171c13e5105829e07b2866c28b051a1462853c4bb0271420e2599304a04f12dc7c0500d89ba05227f9c6ed26093f7e01486ed26193e0626f862f0a250f967ef92f1214e409c1f2816f262200dc84143e587ca3f7c80680411fe6441401580630d7a1de497890a71f024af48664f8187ca3f7c80680411fe6441401580630d7e45cc23c927087cb3fcc88283e51fbe0dd47c0511380ca051c877c07501621a9a7f9cff3204e4bc4853900d1fbe43bc88b817709a20f0c88f84a524ba444c1c18611267e4a24283525d877e409a877c4b92666409e81390eea21f009c1bf9270a0af1cbc1965027a04e3f7c98e8fdf01a24c2488b8fdf25e2429c0bb933d09a2497488783e520ae015c1f5923ea6133f7c01392f1214e403402083e509be4c24841816f262a035c887911309ba190486692bd0df60a04031837524564412984c18b09760f9426f8fdf01ae4c5c88952f19fbe4bc488b90ef237a415c98492f1222e43bc8de90cd1fbe4cbc841817926624cec882532f806e4cba99dd0571fbe0efc06a9112a6634bc488b90ef03124cc47ef900d00824cec379828100c60dfc28c864122254cee1f292f1222e43bc97c911f096243349828ff2a63f12cc97552f9896e062431b91f4a5e34cec1f284eb25f23f7c978931ea61f01541348166a5e34cec1f284eb25e24be602a816704d243ba978d33d26763f7c80690cd0082415c97c930f2692008c014802b21064bc488253499fbe403402090cd267a05fc03186bf23464d24841930d1fe54d2699e8fdf201a0104866817f00c61afc8b9933b20ae4be4987911f094a00dc09e84c724e24412987d11f094a3f7c0bf822326961afc8d1934902424c3a9a4d3491fbd4d2e7ef8063269300a4987d30f21054cf67ef837b26794be6866933b268e420c7ef802907860f0488292f922254d1e01b84c5047a04f29a2c4a722354cee99d933da67a443a99dcfdf06f6133c8068041248605ac7ef806300524cec841533d87360f92986c4a92609446e94686be9f030e6c88743e59f02445c88d930d07ca4cf48418ff3219a4d0e25484cb0ae64bec982533f804a0104031533da67e1af43bc911b261a3f7c99e90a7008a491c866533da67a4cfc140878b07ca446c7c0911709964c349288505220a1284252803b223e43bc11b8185027945c60c29170a67f3f7c99f804120194d061f59134a67f0f947ef8ff3004a4c34031533d9f02445c88d857321994c063c6806287cb4c041f29056a6033fcc7c091171fbe0dec88783832226446c8d084f1214e403402281e500ca49ec99c43e59f02445c7ef838322260e0488280d126010f861ca83e507c2110a99dc18521dd4ce60f292e8a66f08d404e5335805647ea923c4d7248d) (q (ReplayFast.packedGroup 6 0x48ac4538f0c9f0310bc21e8f2d06fe504c7864e1b82f212b498286ef0d96137c0db8023096e3e0403880650a2218dc70d4f819f02137c91593290c6e3c227c0c38f09be4ca47944b5f842206dc3f882bd059e073407380e928222d7c7c091ab03164a9c1c78eeaa54f038c5094f81836e0af416781cd085e10f40c692a70ce23a4497b838f1f023a04320941380720f2297bc4df181e3a5431e8c0d2456165401e809b17b54a9e25b863725ed3e0626f838f24563a025afd411036e084415e82cf039a4a9ca028b5f096e3e0474a4b5f857a10bc3388b5f16ba14cc5ab52a78fe20af416781cd01ce10bc21e80e9235600dc25d92a727fa0f32953c1b71d3e3bac0b992a6a82350440c39412a82346fca085179871e45e2a08ce7d237a395c98d80d51d0d503e165843d24d2503a3c8c791234a47b2a07d3fd0b19084616782c503e60842a00d1a30e1d23ae6e1803b1b691e5e13492328deb09a406242118fe20af416781cd0f2e4ffc4758571042236d4a00940f0dea39daa07c797042250046da82bd059e07343f888eb0ae24ffc0118b5d281e4644a089413831239f2153c459054d50460118db5032e3a241348e5700865044031838101a23a0401c8e3ca82315c4360871125f23852a07c4c909e213947418e89008e128c1bd9300a80336d40b5940502fe05942728e8884231e5c108816b280a05e40bd816509ca373a108d401057a0b3c0e687f10f2e23ac9ff8571023e1bbc3888211064a500e07180e50205500615e82cf039a1fc43cb88eb0ae24ffc0118ded1b4e12b40bc91e70dd61de4a0094031bde011492354038ae237b4256802302f2479c8d18787280637fc0c48df2a807132c282838106f60e0c6fb8df91bfa00e49a08de901a237aaa00c2bd059e07345ae52f983be083a475d3ff1d1e375c47580e302f227ca953c38f16ad23ae2568e0502d6047c37991a511d600e46eb8e531dff039c07180e501a23bfc73980c524a30a2c08148eb9c0a008c78e88a7871e0d623cbc2bd059e073407380e301d246ac3cb8f1d1c0a0e3c0db8a128f2f03a407391ab0fe20af416781cd0a3a15c445388eb1b4e1e5c6f78165099213946ff817f254d1e5e0b9879691d715c40db88eb23a70e3c60548eb836e370c4598ea302ca13c42728f0d1e2a0dec0bf8b54916707740b98b4e914f15c407480e72356008c0b588a7036e22cc6e188eb1d461bd60ee84d7008a083c37a814891d703a407391ab030a3baa459c38f095614f43c888b1a34a0d62453c16b0ae214746d387971bde061c6ff84cb254d1e5e0ee84d7008a1e5c0a447f1857a0b3c0e680e7058a03a445892f9021e045c8d5940b23a6008445387f1036e50047028def03de15c40ee88ea8fe30d2c16780e3058a380c7bc8f191e6a22cc0f78eb103ba1fc2459c4d5005e05ac0c38dd31ec60dd402380630ae64a2492848a7857a0b3c0e692f923a622c416288b31ef2500c0f988a6a807077c71548b3857a0b3c0e680e901ce4be4087802123a6045c45882c5280207bc459940ea5f322c415e82cf039a0b14a0181f327fe039c07488a7281e22cc7bc8e8d03ba3ac40888021092205940b592f8916722cc1c780e701d2504c010848b117e0d74a08541386922304a08c5711e39503e45380e701d2380c702857103ba37bc08888c100414ffea0793ff1c05503e0d981b71d19501ea0381df03b63ad2a03c441086e10bc21e8e1703ba46a2a01c2bd059e073476b94031be122c615e82cf039a22c476b8df123a6500e73c81b901ce03a4459838f1d8e0d24a038020a3a737c476b80e701d2043c8d580211d8e0d2c1c78ecb12ba0dd46dd48b1857a0b3c0e680e7058a03a4458940303da503ca08810f235600841a594131bde379c6fb8df90096474c1ba8da6a82706dca0a88a6a8230b1415e82cf039a22c40f6940301ce03a4a0981b72822229c0108349282b22cc1c78ea303b6387aa09cdef1bce37b40ed81b5114d504616282bd059e073445881ed280650440db848b11660e3c1ae88bf0aea3c52a08c1b7114e1264249848b117e15b410188ad11660d74288838f0d263ca2a07c8b101ce03a4a0781b7114e080446088bf0041502e07380e92815503e0b58def02da05d46f6870d1bfd50369008062a81704ec087848900415026180832a9167039c07488b3116e0082a02d40502da05e46db54059cee05cc6da5403857a0b3c0e688b101ce03a4a018021280a3c64a03c48b06b95016758810f1d1a05b470190830dd61de4a02839b1e69501626e80532809500e15e82cf039a22c47588e0306920d2c78c8f35005e137402994031d1a06cc259816d23ce1bac3bc9405a57a38aaa01ceb106963cd426e83491e3200bc244813b02d6374c463c37523f522c607380e9022200841a4834b0912231c7018f191e6a00bc4588e8d027605ac0c38dd31ec60e0497dc4cf23f522c624484eb036622c47b192f902d6145297cc3491e3212cc017834b1e6a374c1ba940491630d2c79a83491e320dcc45848c786920d2ca0081b5095a22dca018df71bf200d44638dff0aea133c1b9817b25f61dfa463c42f036a22dca0182bd118214cc463867125f237caa01c1b5069213ac15e842f071e500c78a88c10a663ca446393290ce150160238ff2a80706d42ba88c0a80312241a58349280206dc45b838f1d02) (ReplayFast.packedGroup 6 0x12a4763803b1cf11d1e35f91a322e6008c9388ec700761e3473c40cf81ce0394023804500863b2c74d8e5d07d6033c1348ec084231d2401181391da6017c07284a1097e13047638e1b1b7600f41c092710e8e1b147608063008a010c1084e1b9cf205f46dd474981d2039c70d802106963b2c09c8ed300be477c76383731b76011c26784a71be200bc3a492709dbf05ac0be8ec1265a39e270dc05f23be3b1c09c8ed31c360e046dd4e1b9da6043c73c81111d3605c40c8888e8f1b04841df83bd1c7e08a476f413981d2039c09c91d50042125c7bf805f096a0b3c15e8e1b0f1a071c2a3478d9f021e342894f819d820d24217843d0c6e0f12453c8a71f01475609c8f7f23aa017a93ac5b30cd9475608782bd059e071c24c84b5085e151428885b30cda18f47604f7f81ce03a493a413980be12d416782bd027205ac6dd91d51d9e1fc42468547038e00dc7bf523786fe1afc35e917323d2498413a8edf0c3e3b8a91ac62f0789475609c816b26363b02463c48d0a95084672e93b51d3504e609c8ec7118e3b3c6dd837f00be37c416782bd042200dc0e391d50d7e45cc9308edf090a199477351d5a67e3862108c8c704213dfe06b8e3e918f04e476380231efe13242718ecb118e36ea7bfc05f1c37386c365c4b50a2104e602f84b5007600e473c8dbb1c7e04e43658f7f1c361442887c52123aa1442866c2bd085e48ac45384851f0318ec3364f7f9c7e36ec07284c909ca138c74d8ecb008a034472e8f7907a248cc125925f0df61d3c1b44f7981ce039406348eb8b660f223f8c4b50a2904e60b5816f1d823a6c8de84e51cba4c5c0698ece80bf1fc402f81391d8e00ec73c8dbb0d9623ac0b5817d02de3b4c7608e9b097219045b0c4e50a2d23ae15e82cf039a1fc402f8ed71be204e476386cb007600e471f802311d63b4c73c811f0de60a046dd8b611eba3b2c023837b00c53d768d088b096c33b4c73c811f23461e1c3758779037212b46dd8437058a13247ae837b1d960e6c27884ed1db63a6c0c88ee30d1a15bc022929916c2173c2814f5d9cf206e46dd80e701ca2d5406893eb018a3972475c03b1cf23b5c6f8811f0dd61de401c8e3f1b7603944758f5d1d96139474d925f01a2092c9198e5c9ebb48ac70dc63b1dcd23ae93b88b181a23972365c039042338fc1088dba8273017c6f88ed70fe20af416781cd09560e3c36581b91cf200dc6dd8e3f0272084606b8ece827300dc6dd8351004610bc21e8211116247b439e877911d604e426283cc91d700dc71f8dbb01ce03940b580d11cba3b0491980c7030a092c1f58e9b24be3b2a458c3811da6429c3c6c18b1d8108466dd8037057a0b2c09581350f1a0e041ba8ed31d96138c98c821104851e360718a6a8d97017c6f88ed7071e0af416781cd254d08461bf92371d9d048e09188b10de5017e108805f1ba518d60bf92fa80bf084415e82cf039a1fc43658f190046380c02f8e8d006e18d47b1838102fe3944715933f01ae1af41408f4f0ef21e2c92c8eb125163de43c6839b23f63cd23c6c4cd099e3dfc79a83e9226918d67288f1900be3a343c6863506ea0dfc79a8f4f09c646840688e708f1b12ec0b5817302723ac477d84e51c36059a31acf1900be3a3425d8e510f1a1afc35e917323d249147be86351e6a4824758818727fa3bea31ac4bb09c63d7431a851703163bea3c6c0d701a2018c7a78e71008e49dc79a405f82f2420c379828100be3cd4023837500c5017e0bc90830de60a0437586cd00be4cfc715405f80be0e6c7bc8e2b0e8301940ef80788d97008c01d803927fe3a346e98e5102f2035c7a780d11ce21b2c7b1877f0dd61de407380e52466031c77d824b07d609a479a925f1d611b2e0688e7101c603949198efb219a040a108c78d0fe2369c0db8023042212ac1c78dab00ca01c4365874106b108463f882110f1a369c0db802311d6370c01c8daf221e36ac0328f80a40301346d551d382d605ec6df931b1b9d443e2568117036e047c091816b280a05ec1148dbf09d6373c91a8dda9ebb10bc21e83c6914f12dc31a85108f1b08443c688a71c1b0e6c6fc48a78f1a08443f880231bce3d746ff84df23a6229c1ba83791bee37f4915863b1c19229e0118f5d1bfe011c03186bf0d7a45cc8d18779114e443c0c38def09ba4af2453cded095a229a887c02301ce03a48d580371bee37a4255910f248a37f491b8e08a3a737fc15e82cf039a05ac0b981791bde37b46f98167097604e470dc2890a25229e9ff91e71bd91e3610887f100460af416781cd114e386c3c68e271ebb011c2ba84a302fe0dec26793008f1b06dc01180650f1a3d7478a803b1d1205e408f8f818dde1b2c0374f5d86ea45e23c6c575094605fc1bd84cf0f1a4cfa70dc023073606dc798857502fe386c37b870f041e074c7ae80391c8e388c92c8ea701a213ac8c88e6904d23bba7aed1d31e19386e251844101ce10dc217843d01d245cc8d1811f1d0a46ac786838f070247b25afd201267d229e5af8179095a4c14379828104221fc4011839b114e3fcc99f80471c45229e70d8179095a4c14375877909be229c1ba83791f023c449158f5d229318f47794f81808e05e426f8f81263619040c4922b1d46137495e8e1e9f033c248a48eea914f05e425693050de646940118f81114e4bde31d8f44914f)))) (q (q (ReplayFast.packedGroup 6 0x83c1ba837f1e623cb426f92f70a21083e7868f1506f2137c2888f110c763ca2067c05f059e039c15e80e9019e083c36491ab038e0d5a364c39b0c6a0e041bd8e328c6b371c1b98dc2841f033c011805f059e0af431a81c70dea0e0c1c0837b041e37f46fb8df924ba382a107c17f057a0b2c377820f1d1e3d4c78e81b324ba394c1de8f85048e3bfc108c22916a1083e0bf85730d92083c74382111c491b262b98e810422387a107c57302fe477c01c820f1c7a3844108c1b3261a500497c420f8ae60b3c16281f301c6083c0d982111c29083e2b9802502fe083c36491a30f2e3854032806e841f1c3c06892f9041e384c9a094068ddf05fc2208437085e10f47428f0d1e723cb40d984a9261a477c01c857309961bbc8d18e47077a1c443c38f3d041e0344281860d03a607747348f4102d23a9a37ac6350046369c6eb8db50ae606cc0bd930d0dde1c4497c8daa8c6b033c01182cf058a18d46eb85731b5607cc0ef80e3145d18d607480e72356008c1c08f1d0ae63c7416780e3058a07cc70f821183be28ba067c02304221bd40bf8e3b0c6a00943d680cf25f622c2067c7ad0dea008c1088e3b0c6a03a407391ab021e0d2c010803702fe0b3c1629199019e1af414087790f1637ac62e8e2f0f2a3ad427891a11d2131762b9928b18ba077c70f4e919ca603447394deb9ea64a2c78840cf804a4cfc0318e250086033c70948b1804a03a407391ab02fe3ce4786923b25151eb637a8023042238ec31a802501d2039c8d5817f0f5a38cc253839b1c46446c99f47ad8dea008c1088e3b116218d607480e72356008c6fe8df70f5a18d470247ad81d2039c8d58df70056129c011817f0ae6132c9458deb0f0a37e48f487ac8c6b00ac31a4e3b80461bd474885731c7637b470280290c6b0e6c31a8df89d270d5c6fb4e3b80463a442b986f502fe009471d802302fe110421b842f087a0e6c7478fdf008246a2748c0e314dd37ae011817f073638142658505251237aa71dd2fb02fe110421b842f087a3a147ef80411c4538de0108037078d37ae03180431bd5382e6f480d11bd7033c6f548b1804a18d237ac6f51bae008c2b98dd7059e0b146d581f303be317239fc0650e7d1bd66d380230dea05ac0ba8db71b7e13ac0b29269261e074c6d58ddf1b6201942668049073649b46e346f580be378c37a8dc31b4e0e6c6e384cf1c1622c46ef4e0d87a2031a458c521116218346ed84bd0cca150a705c52109ce19fc2b68dab03a60194026926c91634804926479782f64c3237acda70046017c16780e7057a03a48d581c71b6a05ec9a18dd706af148425f85468423008c02f82cf01ce0af407483570dea369c6e184bf2356071c6da817b261a4d0c8d18dd70f0e148410886111bb6378c3328544842303a407391ab1b6a05ec254922904211bd6011817f11621bd46fb879723763c747948e0b0d7a47a47068e3387363c32706c4cf04ea1e7c3c68f251e420f449624e0ba67e387a3cbc02502fe1e1c3c591a305024c340318e8101aa011c0228eeb1cce3c348b88ea28deb008c0bf805f059e039c15e80e301d246ac0e386f51bda12a401487970f0e468c090822301aa035c6f58de91c1300e42a4479781d2039c8d58ded095246ec9148e0d1c091bd625f879701d2039c8d584bf02fe1bd4140878b237649ac74746f5804a039c072806301aa011473e8e570dea39da3cbc17f261a3f7c9a186f3008e0a042a387970a423ce2458c02302fe0ff402f80e701d2182c308860f116246ac7058e3b1c123a447ef80411c65382e0bf8e0b1d263f7c0208e369c770f0c7a28e3b1e113d161e1858701d2039c8d584bf057a0b2c33285c5047e38ee07380e501aa035c71d826d018922c6217843d1dd63c847948f451e490d5e1fe802300be0d441ab860b0c22183c7ae817f11613d76217843d1b7e376c6f18ddf1e8b12f42c3866527720f1a458c02306ae183c308860b07fa00ac45892650e7a45cc8f4878725163d747c087971e8a101c3c64f459e8a3cf27c0c04500c53d760118357116249948b987872516183c305835107fa10bc21e84cf09a20f143cb8f45886e10f479c8f411e8a3a9c33f8587224122c601593448f1b011c1b3435786ae05fc45886bf050245cc3c5878d23c122c61ab817f094e49948b98787251648a43cb8df9267e388a3cbc39b1c0a4cfc7174357894e369c6df802f0f2e05ac0bd81751b6a36dc4588357248a36bc9a38dda916349a46ef84cd0e7a45cc8f487870a0215cc6eb84eb261e36c494782108f2f1e5c26684d11bbe36dc93481851b6a4c3437991a50f191e5e01784a72522141a3c6c4cf0996129c9338dd704230e6c6e341398a42480a011cec1004604e4769805f01ce039410880c7018a092c134826d1d363b8c7ae88b10f2e1e343078f809ebb10f41fe843707e20d2c771860f01ce03a47ae8021021e39e425481711f03052c0228dba9ebb0df470dd1df1d8d0846108802291630e0c6dd479782ee36ea108c2111cb91d26266860f0a0d084606a8dba804704e47698749004636ec0be81771cf23b0474d80371c7e03943cb88b0804704e4769874904223b3c02f82cf057a008c6dd838106f63b1c765803b0072071c71f8f5d0e8f12342a340cf81ce03941f580c6804704e476987490f1a008c7678dbb019e1d1c031478d894e) (ReplayFast.packedGroup 6 0x373a106c35f0882038c21b80e502060c941d08023007e369c03280790daa1c4c1b4815f1b96002c16782bd041a477c1ea8dcf237e071c3d643d586be133c31a926c841b36ec6d382cf057a07346e981b717a608342ba91d31b9e46fc6da436986be369c0328dbb004600fc0728db700b6076c26e916500f2092c36880c90e9a4c0a0afc0231c6e36dc02a8db107aa0ff421b843d06be0fcc6d38dbb059e0af40af81d303be375c1b481cd1ba606dc601840918210da601180551b4e36ec16782bd06d2394c6e78187038e36d40d98e3c9ca701546d883d5007e0ddc1b1874b23461e5c6da8e3b830a36fa1b4c4eb0a4215b402a8db107aa00fc00c82cb087a4dbc1b483630e96468c0698daf0e82373c3cb8db509824d1c90185f50b191d0629084eb058a0b2c25a8741259a480c2f2827c86d30ddc73e415f804638dc6db80551b620f541fe8437087a0d7c1f98da700ca00fc71d815102b6057c72980790da21d341b484cf1cfb1fc46e74e5387aa369c6dd82cf057a03940e68dd3036e2fac0548ac29c8f06cc9de8db49c7b0d5c6e183711b620f541fe8437087a0d7c1f98c029c77038c1fe8437087a0d7c011805507e636c41ea8a2a9c6f0ff46dd8023001610bc21e81411c6e05aca0281751b9e36fc25d932f027a08dc1e44e37804636ec26e8da700ca00fc8dc4e338bd20fc2712c0e701c6009c38893371bd1384e02591b89bef37fc0d98e88916722cc6fb4e11888210dc217843d1bf206cc74248b383663a02360c2bd085e144428a86c103191eb625a852109be15143d68510914f16942c6474182220624020420f830e144a067c1891b7d010625a82cb087a1484966849f0c6e18ac2c64023819e008c10788a71bfe3d9c6e788b31c221d047568173008a491c37c86d100811d061a58f6701ce03a40888021007200dc78a8e8902f2420c37586cd0083389c02087409c2322cc06788a71b9e008c6ff820f1ece0b3c07382bd01c60b1407480e503e6389c0ef8e111c2646ac0e38e8903662d3c0c8819724a245fa709c023019e229c6e788b3059e083c16281f31c2237fc7138f670696039c0748e251c263ab40888021007a061477b4e1380ca01047094e258046033c4538dcf11660b3c10782c503e638446ff8e2700ca3d9c020930b1d5a384e26b91b89c2305ac0b9930b1d5922ce06788a7041e0b3c1628f3103e622ca705c0e701c600dc99b48b3819e229c6e7820f1ece37fc01188b30222382c78a83750e7e389a705c4d5004637fc01282cf01ce0af40748349235600840e38e89007205e470583bd1e960de48fd4e0b9c9a3a240d982bd01c60b2c7b582470452282a459c20f019e229c7b384d51b9e011c0118dff004a0b3c07382bd01d23ab40b981dd02921bec140806306ea3c548d581c71d1206440d988b2914f083c2208437114e138c1d048a7859e083c15e88a7038e017c25a8e0b1bd538366f78eb51d4e1cfc70b4e0b821e039c074834b0042049c28a4dfd804a00ac6fb4deb888210dc1d048b1a30e1512453c8b100be229c25a8547090a10bc246843d0a221eb41e24c5d91d637cc7778eeb1cfa011c2598ff291d705e473e48b180be121425a8547091a16cc28848a7896a10bc21e925d0a8e121424690cd11d648aa038d1e300e1225601b83cc8e1f0a2412146c18c7a18dc336420f841e1c3c36047ad857a10bc4534711805200946f6470f80be12d493546c982f2420a360c05f041e0d5c06780231bfe373c78a86c10d923a2484186f305021c3c99f8e268e1f0dd438846c9898249aa360c52102d605cc0bc8ead1d123bdc08884eb0982502ca078013093d083e02f80cf00460b3c15e81af038e130410786c90e1e37fc3608f4b0f5a05ac0b98ead1dee13ac98780d51cd91eb60d784c1041e1b0407480e723563c541a080250f5a0e6c7988047112a018c0e986bd0d9a4aac71347ad9e963dbc13a871187363cc213ac04723f209d2360c02501d2039c8d58f1507363cc402386c109923dfc27580371d5a39340b980d100c639b435e8f7923d20f443c646c187363cc402380250d823dbc26c871102d605cc75681651c4e074c032926c8e23136402380e701ca018c35e91e90f021e347068e6c8d830e6c79883410f5a1c4436083251ee619fc34f471182d605cc75692691ded1b06023802500c6225436081d30e22083244ac025008e018c35e86cd23d21afc71391fb06c64824032807708fe3ab43538169016639b23d6c62d1ded1c3e36480cf00be0af416781c70982083c26f88950f5a1c3c31486ca8f5b0e6c26f805f0982148421b82c50f5a1a24458863b0d9522c626f8dfd1e5a3d6401284d923f605ac8a485128f5b137c3d6489589be017c29082bd059e071c21b82c507fa1c3c44a88b10d121eb68df87ac916310f41fe80e901ce0af416781c7235610bc91a489589be130428847ad859e0b140f6856c8e1f137c02f82bd059e071c2608511057a0b3c0e380e901ce46ac38746c98046033c02f82bd059e071c07480e72356043c217843d1b9e1b2471b839b01d2039c8d580130d92372c6e384df098210dc21e86f50a2604f43878ddf07e20f4c4ce8895041624fc1498dbe8e1f10bc21e861f07891bd60c58dbe8d93137c36486ca841f03a407391ab0736083c6e38dc31b9e0dc426f85111b961b2631d8de2841f)) (q (ReplayFast.packedGroup 6 0x10402f839b23be1c147568e771d3637bc3898ea28e0b008c01f87051db63d9c7478e051e3a1c4e1c08fde8e0b1c449028023007e18d437d828100c61c140f28b4f0e2622cc1c08df68e273b4c1c08ec68c6b135c923814903ca38620e7c02300b2015c01f800b0082073c0ca839b234e18d476d8ec71d3638647698df107024c8a31ac0410c6a1c4c7178e271c2e1f0470f471386c61af414087790f161c4c3ca932b1ecd1c4e7568eb525163a8a31ad1a70c6a0e047338e0b01a23912382ce270702387a31ace6d1c1618d21b1c063267e38920e7c1cf1da637c40118e1900b23a6c01f804106c64c8c1cd8eda86c70e048d38ec68423460c33041cf8046016402081cf0736501a0e7c2c500460b3c02c81ed01c627d2020c05f008201f4108802300b201f42208437074201040b5821109d6073c987836302fe05e47368e890982008c005813d046a18d60688e4c86c7010472e8ed302fa39e4260802300163b7c0688e3e839f3bdc0bf8ec0808305ac03e863506c6138402084b50a2618a40e7463586c605ac25a92b686c70d8c020c16b00fa008c02a87050082008c02b8dea88ff383474d436382d601f423f84e50e0a4c6c23f84e506c605ac25a8023001604f403e8705046e4cbc21e842f079111fe1b1816b0046002c25a813d00fa11fc35780410a260a2431a82cf058a07cc0b1447f82d612d41b18023001604f400c807d021e0b3c16282cb087a09f423f870502c607cc290849f0b521632382ce9f02e63b0223fc16b25950d8e0b5836309ca11fc6df86af1bc511fe1b1816b08fe39e447584e51d2a1abe25a847c88ff139425a816b02f23b04773847d8c7a144a1b1d4051d3639e40b78dba839f398406a8ef281471abc941405f9c560d8c75880a30e0a3c6402f800b059e0af416282cb08fa39c402b8dd31e6a0dec1bc8f631e9e0efc1de8e511efa11fc74681cf048e08a476b81ed03b64ffc5e3447f877e0b3c15e847f039a4bba23fc2cf057a0b2c0c581cd0486489a23ecdd30e0a3c64068871286c7028c3828f1900be016402a8f351ba639c41bc847d1e9d028e3828f1900be00fc00582cf057a03943cb8dd30f5a016402a8e2b1e6a39c41a18ed7039a380c012933f00ca1afc35e91e908fe05541b1885315f2028c353447f96aa4bbc9ff4363868600fc1b186a708fe47ea1b1c0b306c51eb67158eb11ba61e5c02f87ad1ce2015c79a84dd1dae380c5af878e8f5b3ac46e9879700be00fc76b8e0303b6009499f806501621af23cbcdd30f5a1e5c7b147ad82fe3b5a3cbc05f001605ac16782bd1dae07340bc870d1d191c1602f8ed70f5a01546e98e710f2e05fc0bc8f631d1a1c1477d479780be1eb46e9802b1dae016479a8797007e018c35f91a3180611e42678f63237e3a349ff91e69807017c3d680591e6a1e5c99a8dd28f5b3b5c3cb805f007e3ac46e9802b02e6300c79a84dd0f59300e76b8eb11ba605cc015879700be00fc02b8e2b1ce2076c03186bd0162019470147ad9c5650343c747979ba60e041ba802b06fe3d8c79a8f4f0f2e3a34259805f0032002c3a08eb11d1a05bc02b8e711c5600fc76b81db1c06019498280b10dd51e5e25d8efb03164c623a6d13923cd1d0607380e90222016401046ed896600d437691e68e27035472883bf1e9d11f61df847c8e0b4cbc23ec0d11ca1051e02a826902c102c608486cd0ef205240a3807508fa02c435146f588be03ca36ac03728151b3e25181770a0918d677381731d79177e897832a8b033b4c1bd8eca87ab016498543698e0a1cd2108c2111d3605fc756421182e605dc769420d88be4d3489591d88083005c00c84df008101f603e8daa82bf07749409246819f12d400b8019059610f426f910e80fb369c6dd8023007e019403e8dc700b236dc06792cf1b9d033e6dd802300fa371c02c8057058a0b3c0f68db703b6033c6df8db11b4e002c15e820d0d9e12d40af81c726324cbc6e580d31b5d057e386815e841b033c6dd802300fa371c02c8db703b60b1416781ed1b4e002c15e81cd1ba61c340db815fa80a2d3a067cdbb004601f46e380591b6e076c16282cf03da369c15e80cf039a374c0db8bd30ae20e6c6eb40cf82be033c25a807d1b8e138c6dd802300b236dc0ed80571b620b1416781ed057a14446df818b0c560a3c0e38ddf04a62f220afc0cf1b76369c0d986f51b69033e0b5802300fa371c6dd80591b6e369c032803f1b9e13448dc407d841a0da40af8dcb06be0d0c6d380651c76008c02a8db11b4e36ec01f8db5036600b403e8daf1b7e05ac0c48dcf077e18d497a8dc280fb00b4083807d0d461bac3cb80cf1b9d08366dd815f1b96369c16782bd01c608340e38db50366474c4f9420d86d236ec10681df1bae074c9b783d51b9e092c275802300aa36c40af8dcb06be369c00c82111b8618d48bc8dd30a4213042b692030ce616042fa85df1bbd0f5601180550016006416782bd0e1a1d040e642119b4e36ec011800b059e0af416591df077e0ef40e68dd31b5e376c0db92ef1b6a091c8e98210841b008c6d3815f1b960da41ea820c8d9f06bc72343d582a201546d8834300ca00fc00580e7057a038c16580790d9e1b5438986a700fa36bc1df809d07820f546e791bf26360902389c02d005e36d48d38dc28dab0d7c23f810724da36d48d391bf0c6a) (q (ReplayFast.packedGroup 6 0x4940c84e2f85fa3102715c099048d389e19091849c4b087416a4e23890e120c3024e1f85aa45640d3849e9c3701543dc4e198bbe476270bc2b303cd385623583230d19384604c80ea9c1b159c24f4e0b8bea127a702c5eb2509380e17e91529bff1ae41954dfd8a9e47726fcc31b05a937de05a845d01e137ce29993ba9be304b40cb4def8346449a387c2ef0e1d37b624f85e502ba09ea2f7c2191b9517962f285ef093d37ae1098242877708641dd4de9824a065a6f3c1791fe5378e32591c484bb0dcc12e42c58c620b12367c4d10d9d377e16e93f89bb70b7c9ca4dd7830e4bca6e9c04b26451c3e2dd870e9b9f0c349c148b3889e22ca1b1c4cb06c509d62528274839f12c40e74dcb85da4d8a6e3c0452671193601a92f48a3f193428f43a5868e0e925afc45f16bd23ae18488ea8ddf0bc4377463588ce18d26e1c053201936fe1bf92608cc70b8c3314dbb82ea49623c0c0510f0136de16e914091bb11a446e474186961d026dac03b25dd36c622893d89b5f016489a4dab8076489a6d3c30f225a1f2c22f8b5f01e2171c04f83f498bb111c2394c03812e03aa387c21901321c3a5afc30f0cf12be60a7922091d7116c9a8433188b60c0c2e68331065d237618f80f891b3115c23848b3813216ec1e44889a7a2220e350918090a70bb40719147085a03aa3e0c0a908ed030606092be8f77471c078424d8f9619ec33b8421049a1c8a3d6c2c3056e07223cbc45d015603c23cac2030f7d1e0e32591c50a9e485a3bdc4710e7f470c33c471386324412388c46b06461a22382d1cd08e51bbe2da866a8d930b2415c812503911b06176935904811aee1768295024a4d649b146358aca179c34246038abe127a2c0c6bb01e5146e2f3877a8a170c8c958447f897a04e212ec4cf0056129c8b69229080e142c938425b84ba0ab412d4479808a4ba221ed173263d0d8e25192ac86af0fa430142c58cca1a5a13ac4cd0c1a141a0e7c2290241033e01a928c80fb12cc067405f80be01f20acc27d22fd03a60298158819f00d413a40b380a61eea03ac0350966479a02fc05f01660d5c6f580b300ea0d2c0e7874100be477c25a84e30a22145406780e903164814360848481d33bcc1bf8eea819f0af4162863b0c820cfca014075819e073c02f80b3096a010416780e7058a03a423f80750696138c3a081ed0a220e6ca0388db004200fc02b82c5059e07b4a0388d911ba0b2c03186bf0d7a1de436683630c6a37bc70b8e591d7a11e431e827918790d8e2208437085e10f47028eb52352444c7394075886e0d8c2178441087a017c05981cf23be3c346fc80cf08fe0104011803f00c61afc8d186c91d0a1af4366877906820b3c1628e2306ae019479c81f30c6a077c7538075030e015444192d11cd10d5e1ab802286c702cc1b18025004e1c446f4932f1be511fe8ef8dfc88f30194877436380be02cc0118357008e010403186bd0ef2033c0e784b523be0d8c27291bf06be14540c48c5c86c70d7c23f940720190d5e00b8019096a0b3c162852109be127c28a851106ae15b40a881ec86af10dc16282cb087a178434493290b1909d68f6916b23cd033e02f81cf06ae3b2c1b180b323be3b1c25a8041019e3b3c015804700c609d491b851b1dc5033e22084370046033c1d0436386ea386a1abc1cf00be0d5c1b18ecf06fe386a1b1c0231c320d2c0e787411d360114059804100be033c76d863503ca1be436892ab1be10d5e0118e190696073c3a08e9b008a02cc020805f06ae3b3c0678edb264637c21abc02300ae035472e41cf8016008a0acc4dd232902ce0e78023007e0064020805f016613040ac8f311d96388c6fc806506c64cfc35e87790d9a4964753807903a6077c79c852109d6480c29083e70a86148400b8019057a10bc23c83570cdd11e621b82c5059610f42c686650d110d8e1c091a71e190566011803f001601040ac837b099e4c9c267837b0082379c92183631be50566011803f0016010402f8ed31bfe389c012871300c61af43bc81591cda015475684dd0f1d056602f8ed31c4e37fc011800b0e261cfc7b38521007e010401280630d7a47a405984c1039e005c00c82bd085e027c3c0805b1ede13ac0ac81d306ae19bc95443578a4219fc2b6415980be002c389803f0082009403186bd0d9a4aaa059c1cf004600fc020805f059e0b1407292050e220d5c03186bf0d7a468c8f48581068605640e981ed02b607cc02a81510dde3b4c7448dff1c4e39b40838ff3036601943538479154202cc1b346ef8686008c01f80410e22018c35e86cd23d2481426783670dde38546f68e5700ca01d405980b511121a8a377c023007e010403186bd23d2133c1b383430d9a1afc08386ef1c3237c472e80650d4e02cc03a46ef8082133c02f8fdf266a3a4a2c0cf311d9638443bf8e8282b31c14020871100be073c1ab92fb004606440ac8055007e0104388805f039e0d5c03186bd23d21afc8d180171da63a246ff8e271cda420c7f9873f0f023c542588f671ede1e0c7b54357a40a008c00585810e263cc46fc838107063c341ab86ee8e270dec1ba91df1e291c160e78deb039e1c4402087050b023b2c97d8ed28e0b073c02f920506ae01043828b4f1c2222cc1ba8b668e0b48140718a0103fa038c4f941cf804601640e78191058a0b3c0f6803f0016) (ReplayFast.packedGroup 6 0x63a9fec69527f30a3419f5275889a49d299fc2b304264cfa9f5c69527294f660579212a7871044920531fa63e1cba9dec30306554eee1fe9186a6d31cbc3e59368a55f0d0c95753b985fa0c0c68353b58156036a9d4c5870c014e8e29593c2a6871c6c391825503324d0a9cac297067d3c7618e8f1ca7230c442cbc28b067d16462c8859709014e0e271849ea6e70ae413e46698b6619a29b8c68f1e954d8e2268ef2a6b3113433753578b1e4d46226866ca2b7053c8ad534f829e1c4c0f8924d85924932957c053255e370a9a0c319029e0a2c9a086e70faa2d7c9df85c70a9e4f2a9a0c28b061e117c078809f26821c4a9a2c31d0bd61a4c344512986221a4c2f591289d630c747585337860e1c6c99b5343828207b29a0c2c915f139c618e85eb0d2639c299fc27b0282079a99cc14f23fa1c4a99bc1ed0282095299ac5c726e54cae3499180a4270c242ed921311d522c625e88b0a64f09bc0f65323897604f298fd12d0de94c663e58ec705923af298bc4bb03954c368aa93f3064d4c2e3988f249bef0c1c6fb5237863e48da12cc0b508ba09649b880f0a60b12dc2e2530386260cfa2dbc5b7093d4c060bd81791f7d168e1a78349078916762ce8d9b0ba2362a2cec5cf0bb6361a23dc5a308f6167297dc2db037538362b08e0ca5f3148c1d052f785e204ec33852f585e2004c2df92f3848600dc12052ef8d224602974c45f061e03c296cc2f10b824b4622686708deb0c3c37a52cf9d8e1cba95ec32b225e3cd295bc53b1ae54ace2028d2aa56312ec25b8244a55b02bc0548b30a54f022407552a38a9e07c2948c495091a1812946c4bd0a8904d609a8244a51313bc30252839dae19ea926c67f24994a060d4938ea4db056c0f8526b8d6e15e2934c38924e54996231868ca4c74dc412a526182fa3eca92cc65524c5494633f82d5249b07ac13d45698ac615a424f5243896a231c28950cd8f964334325830701c244b43e5824f0e4606640f9523b817a02dc010523791ba487491ac05503d9093e184845f16be093c0784e258ca63892913ca8f14a2173c549521d83e607b42758166887b10f43c352058b6a1a3c6d852018ba24d3a8fcc2db06593a162e08e84a3db1b8c36d80da92fb25f44c080209ddf163c7774ec788be0c3c89687cb1d8d478e18e93a8a3ab08fc2628242a3a7171c1fd4df9843237e28e3c24105aa045c0cc81baa38b1b9c15a413b8482130409d40d98dc61b6c06c4e1185de38428ddd3690faa1b9c3cb424d861a1c1c12651b986060cb20f1c3050f961c6c0f18722a26f104489b51ab88ca03e28d4c5eb04f907a62ac81e8a33f13e42bf519589de18021e3c43b085a0f1a8c3c09f01b54506235914a9edf137c7b747bb88ba1eea88dc1a3039142362af911a8147160c0514fb7a28241a48468fb6a28345040bb817d20b545e69b79092a2d7193c38891dd08d6139c779516585da08f40755149a6ae0cfa786c3051e1945167dc909302de41c28a0cfa502e23eaa89cc09f11b944d63488772a25713ac2b6512789f642ca345c4670d161a242af8e0aa23715942df4ed38b8e027c7695113951a1564516510f841a34da877c17f02e6425a866c54f277d420e2c782408b530eb42f185a91cc140368ee8e150c4e1a82765c30f08be3b2c9df4ff39f623ee40ba8fdc9fbf086413c4f859f72408406890429f031f2c4754f7f884e10ac1d04f7d8b7609027bcc43f07413dce8fa85131edf13843464f299e523ec277bc54f1ded180e23386350c061a2a7b5c45d061e23ac05a8eca846708cc16a4f67834e14a27b1c2190bd609ea7aec4e707ce18027acc7d50dce3cd2360c1310d813d4e9b793c70d0d3d3e04482469c8f0c847234f4b8bd61c427a2c45b1b9d3d0618f91449e7b4e440f84f3981520962749c28705da049410c8e929c23113c7084f3588be4762798c6a525653cb602a92a0916710441d388b29e533ea40b88fdc9e1308642dc91470ca63c22792c2fd065539f623583231cf93b8e7718d049e430b7432f4f1d8bf61a3278cc14103e13c5621086789e230b6c50b4f0d8b9e4e8a0f1c1e30ced3c2610c9147063219546f64eff863207ca723c5670ac2391a066c68f0bd603343364efb85861a3277bc5c70d193bae0a18eea9de7452c3374eef822e0902775d089267642ca773c6510c9e3672771cbbd028631e276fc54f1db7171c70a4ed79bfe1f5a769cb5f1d9744ac0784ec796be445c0784e4d822a393275ed19f277d3ad632a81a705a916e617681310b720902126c24d03cd3ac62f58e709d5b14d40cd81ba9d4f119c3454ea38b1e372a74fc52b0b1e1b020f1c2b303c6095a702ce0511053a6e073821b22893a56516814313fd3a4e04c823e9d23113c8a54e8f80aa0592746c08f012a0082744c58f0c2d3a1e18085df0f2d3a16177921c9d070bfc1808ada9d0314840e44e7d8f72015407c4e77815e036a739c143211139c623386889cdb0b2415d82cf1c8939a616482bb0481399e67d80ab15fd398610e858c8147028c95a413b8482090c01b813a9cb31adc39a48bd917222f424f49a7934e26ac24f4e578a6a3022729c44b14f139462f492a28a530e242944e4d84360082723c2ed228a456410e849e9c1717e47054e45a2b24b6416a4e3fa3b227a271ec30105fa2bfa717c2ff1c5d38ee0a0825a9c6f))))) (q (q (q (ReplayFast.packedGroup 6 0x35c80e4ebd8806102c69745b78f96068c18c8ebc8b1b10a42c641e1861603840f045a78b4e16da334c44d0cd1397617f845f04120b6438ed1251b9d1c261818301168101060208261820228fa020c10104c2460438e831700824b3423380ff0d12171c38482e7067e0a7412481f51cce4d0ca3c820120851c2672e871d04c2460402092cd062e0a743844e5d8e3a09848c084672392157c07f831700823d4c96686890ca207d42e380c91cce4d0ca3c82011cba0ce481b4e5d8b8e51e40648e670b8e4d0c100833f1cba40c4315947b207604dc0b89028a6872ab45c4935d17610106080826108ce478c8ed92cd0e3a46048e4855f0aca03fc18b86890b8e19449a182e713fe27a49af8657008250b49b1535f951e13ec9af8a90a72702ac203830b29094d7e2ca86150f5e44b45168a8326af0c2c3cb5343a59a1c74130846723c627fc9ab82eb26854d5e38e826108ce47242af8565259a478c18b868913fe19449a1804122b24d8a9a1ca8f15224e9450b52cd82022a32935d26b0fa545e60a091f6a20b36c49c993989e2b12f42a342618202098271fd45f2599098651f826115250f9e18991f684c30f9c173826114a2085438e80ff13d2117ca2380a91e2a441418981a303da50cc71f510594a227fc516935f29053c561f3826114a2085438e8a8d220a0a749ec8a83082211841d38f150626068c0f6921d24fa444e02a83f29e2b27fc5288f1514590f9e130871d0c962a3488982eb142e0b7c4ff811914a2085407f89e9288e51ac1f3831301524d0c38a93570459444e50b911313fd3c56100855922f10f9e54989e914a2285c33e8a2c84c328fc188871d151a0f9c32782eb27fa0cfca308a9313fe2a3c02084fb04c23c545164041885e4e8c020546187ce0bac546871d28be285c9d6c9ff259b046410390709e2b156410090d5259a43221f3ca8d0e3a0f9c1738f14a227046410393ac87cf2a3418880ff0e3a4fe419f9461152627a44ff8a91151e13ec2ca91bb150611841f381a323ee502c13582690f5e186c1fe924087cf2a3c27d8a93145a444c10090d5219243641f39304a913068c0e35461951a1c7478a53ada56e4eb29acc02305a94ab622691d70cd93c5654889ff142e04649d28f15051a2a3a78ac53528c11c76080871d147d1c8624290ce8e3b03fc78a8467062e1a248e485650abe46045469489255a1c741758819102a4d6238eca91145a27a42e3830b14a22a3c79c871d0e4244c4373873b082a38fa384c709067d4ab62e38317052e07d412493951cce0b9c81b947903fa2fb49568ac4a9134604546828b27221c261738708a90f101c0559485a3da1e5aa1bcdcf22ba37ca78acf15244f04045494f159e2a040407f82970516489ca1b548186125134547522793d23d649138b5ea86f0a2c5284f159e2a50dc0808a9305d60cfc18980ff020252045465483a4ea2a3aa1bc101151a28fc882c10101fe520c15b82bb05ce44140f9854f152627a49df845f286d44168828a92a9070cfc189948115250786896871b0e4603bc0f08254a90327a422f94371b9e28b2a1bc7d50dce4764528510593d250dc8828d050cfa31e2a1bc45f17a22fb47ac8dcea20b14d4a1b467d8ab2117c07082150612192c0fe944503361f3c370867c9e2b4e4418882bb05d20b9c8828f14a8ff45743304f15951a1c2685e8a1703fa28b233ec7090cfa3c540f3547d842a5112a3dc00d001e181e0d6860684c3068c16a826103d951e66188adb18824d7463552ad842a0964608459785d2165a733d2ad1ccd51de183944aa2c712d48b15475898a171299cc28f267151ce1918f4b03ea032a986c2fd261951c608a801d002e031c141546f8a8216c4335546d88c64f229aec21504b30c1c12c4e178286385c9ae546b81c227a2a34c44d078945e686a814322f1519e89288eaa42702d4909533781524cdaa32c1772125300e22782f318054b3696691f5096e19aa8c7c055231d50ce37181412865518e17a9274a6330c6498c5461a1e24eac83e545fa6624eac33540d98612117c05480d901e14fe618893f8a7fb0bac18893fca8bb0bac93a54438a6a510aa2dc1e52125516614d90bca8af0b641174da788c2369a78ac25301e1078e3e5864b1e2a078aa2ac2d90659514e16e8660a8a3113c93941d583aa09522c4c4ed0b11513e2e38616a89b3cd42e7944b8dc6512638f8f38a88f0c1c1878d06a88b066c16f86aaa887165432e4f39842a3ce2a20c4c1032d50fe20f91d8a87b0e242a351bb861e46eaa1dc2f724e950e68988df29da70c640a7830f08be2be4769827aa86f12148785435a2621974113c7030d56089c0dd52b79cae35dc60f85371b2d395e95b85331cad4ade95b8c1aa8671c7c12a54319e4a4fcc12d542f85ea1694336542da2b20bd44d8542b85ea0b52a14c28f04f5509e0e38521284b13042a15423863a119ca0a855f0d19508629f85411c1545ae191865101ca45648b59174a78717a49e1541f8bd61a328b5c53f22d5507608b941b8a56072a99ec3052679506627a8190a82f101c73b541588ce127c70585650d194e5618b869327295046044822aa57b0c3c95e540f843e09eaa06c14f0632457a941c30325054fd610a93f4a7e30c7c9f8540b8f963af2a03c54f0ce950160d18712a8070b649de540185c237ca9ffc10f0222) (ReplayFast.packedGroup 6 0x1a5aa7dd4fb1b9a3cbc1ba8f12a9f753ec6e283791e1d53ee1b8837f1b9153d63078f06a9774aac70053a38c1e3bd2993c6550ca6043c1a484c7093d49161de8f02a447195416882c70ca23bb49458f0109d246642b652099ef64a2c78d51939e663c5c1ba8dd0a293129c2528f22a23f06d48f351018a66084287ac4a706e648a286ec4d10a0d41f626f85149caf187c9114e4786020b6410a832703c21cba6f3c2c9264d357e8e68f249a370c0c22494e49a2f15646f14d11860211648e84ca785c614d41084b998ca2391a3c8c45904211e3e93e83d5223e0c6490b82a104f91d8e01584ab24e1048e25981228e871d0c7ea90fd06fe442a3a1c7431fb60dd4880474386e20de47e646698e8618ac311862921ce3f0c1bc90e5249e19a23a1c62b0c463f0c31486230c56439c334862b0c461d0c92790e48e87188c31580470ec61d0c84d47638c56187c31190f52326061c85e907d096200a46f38fee8e8718ac31187430ea248223a1c4dd0dfa401c3c790bc8de301140b980628cd30354828453d806e0f2a207c4dd0de1046e1c7802f0f2214f203ec6230c5218ac873807d097218ac31194f481b3438c86e837f1f7501f606c84b50c4601f408d86691a35046e03e850f096a188c08d86691745046e08d820b0c56188c85e407d8c4618ac25d84b50972046c20790e121e241f4299853500f9103e08d86230c5612d406c840f041642f232cc2f322ad103e87885331a21046e31484b90236187c31584bb048a026431190e721c2329c537411b8c5212e408d8ca30c4618ac6af411b8c4618a430f862b097612d425c850f01b219a45cc8e57173e345c87a90e721c243c432c907d023649143a187632292103a76bced72715103e2e3860b29f6103c8e1c45727464e2a8a4c4031aa9395e31186290c5612e46afd4f521cd329e1bf8fc29733143c31586291abe53f45e140d9897212d425d862b0c3e18a43118b991cae0362602c45908e6470c5af40d9a9e6452406c8d5f180a081ca5d8ca729f3046483040d9a9f253cc07f8061081210146c48b3f0be217a41e58d051b3a022406c54fd9b2e1024a7cc0611f79395ea7c8e57096a12ec315861f0c52188c8a494f3256e439c204810114dd53ee6b085e91aa152ee17294bb067d53de7e090b502f241da39fc4570e7d395ea7b84b5097618ac31194f90a6a14cc72b9149180310246004e57a292395aa7cc4b50c56188c87854f78c5618a431190e69733143c25a862b0c52188c5cc94f6a2930b9c8a454f59f860dfc8704b9997322e7ca7a8bb897332e6429990f097332e64a7a8ba8a9ef187c25a86230a1e18ac31494f317462ef4a7ac40921cd53ce175866aa9e3102c23a54ef81520c1ca4553d9842a4f6298fd31f065d53b610491f8a9d7115c16e94e98606539e6ff8472a9cb0b74a71c8d91bff37fc3bb54e18f623c829bcc2dd041214d49bc91f8a97f16d4a5f54df8af61adc3b854dda6861cdaa2ec69528b9536e1908686a9b311d48e693bca9af0b6419554d58d22476a90ac64b033648546e7440188aa1004238546f861a1dea7b1c2891ec54ede18f918484bb011c12e539d85ea51ba729c4491ca5073e01881ce857b0b3c02f852b057a07323c1c30f0f054db6100939c8163012405850c586124eda108c4490421427e84581772185402617e8dde8d8312dc360500188ae4db4238497786060bfc17e8c4890af25bc4bb8857237625827fed09f1ffa40240ee9000a13f427c862908aa9a70b8c32f54d1a72e283aa67ca4d1ed62792a66c44713f5532e22b845908aa2ce2a64c3010f2d531e02a921ea98b0ecc1d88242a98711841d04517a92e145a80fc46107e510c6218901ea91b523423954c189e2127a84ec40b081235927e7d0f91f8e3f3c7eb4fafa13a3f5c0ba8fae885710e421583c8a97f0bc433853a3a7461f5239fc73f08e54db69b6876aa97b115c9c554bb85820adc12054b988ae0c0c8e854b788ea52d68e6832ea96716ec1e654af821e52baa58c4510ce1520e1818de2a1ff43fc76243ab8892111c5d740938756024a884c06101b937e60728df8a1ff37040bf8ef89f7f3efca4150f9a1f243fc1ba9108a95f044c0e454ada1f23f1c7e7c3731f9d43e61bd838121f152ae9cb8ae0a3730b748dc4e4d8ece1772043c2ef1d1a393404354a98a56017aa53d397146552962058d4aa94712dc25d8240a13b05cc0bf909ca4230b6c565425fa422097aa50c44727cd43be17885bf0ce11dee22b877a9f7f43bc7df81751f593efe8778fbea93f05a41f8549d8616522aa4bc10f292d086e1ae8011093d024e10d80928a97122c24c854a918f120c463549b8b8609021dcc449088e29fa1d8c3b90761387e1768e1ea9330074062549782220632a4ac30b18994d6e176935aa9270c742fa940ea9230b74195548f85b60b7450e548da31603c2a45c459038203c2964c65104324b22a42c40b08122e82a41d0891f6605dc859547b8892111c596547985b60b74462546188923c82a19c449088e349aa16d12d23b14e8e3aa8472a13f077c0ed909ea18b0794862442985fe10a29b1d131272d4d7e22c83010b01095e17e8256a6bb0c2c153483790b620dc9cb887888530bf4568408781d600842148086a03f10e41d04fb5a0723ed4068901ea6871d5423a51258816186280ed0b11f66)) (q (ReplayFast.packedGroup 6 0xdcc6e2403f807e0dec1b98698807f001c6e4838100763c3a003c03f000e01e403d91a71e2d01ee003838300f605640a6817f234e3b220acc159007703a401d8db482b3182c32986511e2605647688f2682b3182c3068eed0d7e3c8a0a6d1a701d23c4c0a68f23030a3a9493e8daf04960e6c1e883e91e3e3c9c26581590b061e220c2c4d107363c7c0ac87850ef2371c71041598a0615cc764414d9dca3bb203dc0070ca2128c8d38f1322923c6c1628f2a807f1a64003c10f0ca619541a5803f093e13a42648435085a10fc16985890df6001c1c084a701d20b4416386511b7237846ec836b03ee36b40f28dbd0ae605d46dd8b6916e21de42e692b8807f001c1be8381098a13042538341058e0b3403d803f00ae01646d98db91b9a37546ee8dad09a20e6c6ec851d03ca05346f08dbf04f205620a6c1090b06094c24086fd029901ee2628351085a10ec44a848306de0e6c26284c1094e043c6e68dd51bba37648d083e90ade132c6d98de10b0636b4024851d069636b41a082d1087e36a4034802f071e0194010898300f64e32003c079000e374203cc10f09764e0a003c37f068203a47a68ef91dca3db42578185000e39bc6df8f7124fa3abc12982d1058e0e6c7b481f71c5207940308b62800f36fc16382cd04960a0c6d7839b07a23da408786fb09823d9428e8dbf1ee2134c71480e907aa074c73780431dca3db42c1800704ba1ca2003cf711ed2134c71480e907aa074c7378043059a001c03c86d30ece1774068860b1c9e08d43c741859dca0d4402b91a107d645c491f84c91d5e3da4714804503ca0614125814d0df2097636894ba830b10b421d91ad07990566329865109da5412074c2d1058e0b340748187030a097475c84f11b5e4c9c1b285091ba20dfc0ac8f4c8a1336bc27882d1058e0b341c0837d02b237321b2cdaf09e20b4416382cd1b8a3c5c1c18f1302b346648d083e902b109761b280e9030a3bc407481851d8a043c07486fb098a13c475d8eb30a1a06140b5916d04ba03a40c3850884bb3994021825d25163c061cd8f00a2db10b421d91a107893aee75980e9030a3bb2759c36501d206140878eb29d730d9407481851de13ace2638ef10df71954329834b2981143607481851b810d9607481851b8203a40c383650a13061477c436581d2142499384ef0caa194c263834924060dec2678047030a05ac7628f011e0e15cc28683648a130dec02380e9030a05ac776825d21ea0d5e305950c84bb00ac36142378ca6194427785fe81d305ac07486fb046e3a746dc91a71d4a1424754825d1d560d5c75d862d0c9e194434b8ebe86af09747558ee51d720e041ab4509870214247558ee51d7236fc75d835786ae09d26dfc6530ca218b4768450986960e0432a843f05a610d4216810f22da3aec2c484c1098a3acc75c85751b7e1844284516d8702129c3a483578f0e45cca8842378df60d5c6de82370f0a1de46dd8dac9e5f0dcc95a46bf8ca6193c8ff423786ae08dc34cd1a71b8908de07483571b7a1bec268816b094e08dc6ee869921ea140c6e485732a111a660b586bf1b9a194c328860b0c1a37846f2869906e63724768c4ed07d217fa34cc16b0ca6193c328928b1bb21a64145879c8d7f18448f0423786ae1bec26880e902d6194c327823728ea3b94a8343578df61afc1ab837b008a4a921abc6bf0ef21e1437b91730df603a40b58357234e45b47978ec91da236fc7704f2fa2923cbca878f230c223c4a797c4d121ba140c1c183810ae63cba8b6c6530c9e08dca3a86332a223caa1abd1a701d23b9435f87790f0a1bdc8b986fb09a24524a87914902d6193c3288ec91e1e3c8c1cd8f1f0ae6140c305860d1e563c9c1ab828b0d351afe02286fb02d61afc1c0837b234e3b24787924707363c7a772c6530c9e08dc31c94748d7f1bec074816b0ca6193c8d386bf046e51d43198f2b0056486a35fc6bf02d603a437d91a7094a36ec71046bf82d603a437d91a7094a1afc3c391732292499a35fd14902d601149238dbb09a24a6412585070c1638d413a8ee500561bc491e86be9dcb194c3288f270f3a3c7a252c4d1008a4a6412586511d9200ac253921b1dc245b428382750c1618447728ed106ae1294766516d894e45b290dc4a70ca6193c11b94750c1649c48b390dc894b193c32884a52452182c34b8ee8a3ff08dca3a4e13867a486a37dd51701d2062c6e88eaf1daa05ac140c04523fe3ccc1cd8f691c52135c92386fb1c260a0494951ffa3fe38a2a8bc0e90316374475780451daa05ac8d3919307363da40ee92470df21b44a5d8e28807700ec16882bf23be07320afc57102bd1d8e8b98762aa2b194c32885ff0c020f441259238a627011498955138b9a3e3a91cd239081d4e0e32a865306964e0a925c37b008e492aa88c4a72a1f0e04933524589c60652286c60d248a4e8a074c0e91dda4c9c7aa8ef90a1a5436a7e8f0aaa17193c32892e78c161a5a074c1951b82542c77883751d4205ac76280e909be4b9a074cec51d4205ac07492e7a5ce3c02074c16b0caa19442b681d301d1542e32a8653021e0d2c7aa8ef909764e0a7aac4f503293cbe7978f131eaa13a4993550987363762a83c60b23c23732a82c3e90c11540e1bd83811e1d5406251856f0a0531166228c3f0b9a3122a7fcf2b06ea3792a7ec64f0ca2) (q (ReplayFast.packedGroup 6 0x132e26284970912150c1a4834f078a113c40f834f06920f1422788291fb214cc40544c586920d3ca3444a7891212442658349069652b47eb8511092e0d3c1e28427089a150c7ec84c5094d132e252849709120d2c1a4834f06e2132c1e2844d0a86129c7e944cb891212441a584a506e20df47e8851106920d3c1e28427098b19a41f844aba6521d0a253c97b133a14cc4d044a5891212441a48fc706963f141bb8fc90a2219a47e583d308120d2c1a792ed133505de233817689470df47e8447988b20c1ca4643c785ba357c23a436589ba4aea1b1c21905da4e1a1abc2e7272904363b684748217042c08686aa8503080c8d74185824a072a0bbc34b069e38ca0b4c40312c1057e31b85c482b3161c0b482770c0a182430e91808213148429281f281d3120c3a340a38952141203cc2e30a6a1124330403f807e2eec6ca84fd1aad00fe01f8bb909f22e7201fc4fb09fe355201dc5ed07e1001601d800480674e8ca7a8f5a805f01140b9815e800f102c68d4005800a028c0038dd100f23722003c0a3005e001400380e9007e3c3c7998341095612ec0ac932f0066392479f92b50e7a042423e8f488213132426f84e109ca3cec7a18ea90a3a160c08486a4807f01e4051800701d20b441638177007e3b541408eae82ef01e476a817306ae3aba051c0050146056401982c5030a3d220acc0051de1028e05181590736004c7c5415981463c0208dc6111e05028e0518ec5023600bc2b781590f0a1de40bb403381d24d1c0194177800e36f41ab8e9d02ee12920acc02f000e36f41ab86cf1d39046e0028ecc8147028c265802f0ade128c00380e905a20b1c08d8dc502fe14143c2877902b200fc752415983ba11e208dc02f0946001c08d8da9000e05fc94587630f0d028e01784a3000a001c787811b1bf500be002802f01463cda017c0070caa194c087834b00f2056478b8f650982380437d849f1daa00bc75784c909d23da40ee8dd102e6011499086f082b30e6c07482d1058e056401f82d31d3a05dc6de42d382ea05fc6dc415985a6001c07482d1058e043c78d8f1f1d92130437d8ea503de0562169c34b000e195421f82d3086a10b4087836306ca482494584c11c0e1bec2c4802f1d6e488c7c4921b04ea3e1a1b2c4a7000e3b7426585072a163ba21b1c36301463b621b1c7850ef2043c1b18f7b09821bec75b8dbb1c610d8e00380e90ae62e7a1abc0e904bb0b44163803fa3320f52019cee5078d0016002803307fa0972019c00507fa0b12002c0331dea00fc0198005000e193c328835706ca3c1c3128d571aca358c267844908ae11b43b5876d0f9644c433c867505460c34330856f0a3a1e941b143658ca2193c973835780663c2a01fc03f00663be2026cea102ee3702019c033000a01340c28f8e809b013401943558ca61944277826b0c0101363168e131dca10b421d83cd0c5a00fc00380e906de08d4241829d04d601346e88eaf2a2a05cc76a404d9bca3afc0bb9514806700141af800701d2194c21a865108763c4c7ad804d1eae0d540198e4b06de120c2ff920d0c0100ce1af86530876194421a912100663aaa1aac6271ec1013631086be800b01340028f13030a3bb2002c04d002600120c2c63f29f9004e3278651067a1a72002c013000a00fc00380e906ae194432790ff173e43d45d28ba3173a1e1c224845722e6378c1518211220215d41aa4013809a00fc0098f4c809b136401f80071eea3d8479584a701463e0c0c28ee90aea14043c291e9252a013471c418586ca0faa051c6550c9e5092002c0a3030a00142b98ee8800b001424180a3030a3d841b284d9007e001c07484d1229214043c38f0b22e60dbc7c68f2b1e5e39521b7c03726590d967728f0a830b028c2e3854f007e0d7c00284f309061364003843508760d9478983f1094e0dbc0c28f510ade131428087870f0a45cc8f487811cd6015413491ad1c964ad47ab86330d7d1316306825d1ead0dbe77a8365814600fc002848329fa18fc0c28365000e03a487f8b9e86cb15bc26243559b7a0d5476440a3807e3d347ba801386de53f2002c03f0caa194c0878365000a127c00980a31eea18c4a7e40a39dca1422009c0e9021e194c32a849f002604f401f84ed0a06001c111823512d200fc26880070ae6390476480a31dc11426074803f0a0743fc44e85731d8913b632a864f09da150c7b244ed800e13b44b44005807e130400284c50ade13b62b88ed4898b00fc7b285731db1001601f84c509a2130425084d9000e00147b285010f0a47a49378e2c800b00fc262800509a3182ca7e83eb9eea18347c64005898a12841b2803f000e193c32880051eea1a5c1b7c63f1df1001628e84d9068614043c291e924de001435285831c69001626c85010f0a47a4002929486cb13642e3803f06be0d0c00380e9086a10ec7a68f1307e2129c1b284c1098a3d447ab856f0a3a160c30685010f0e1e143a291e9021226f43c08eab0c8e4c3c7354365894e001c32a86530c9e1944087849f06ca150c7a843658ade14743ed89c7133a17342e98f30858b10ec21683c484bb03a49a383c682b307745b3403f886a0d7c07484bb20fa3de2003c007007e469ca7d8159029a53fa0c2c6550c9e150a0acd1a7000e00fca7d8f49029b193c328863b0d2d00fe01f80070076464a03dd5031b92) (ReplayFast.packedGroup 6 0x1db48e491310d2201e441449478936040440f880508121fac24b848908ae329c23a88290ede0baca2e86b5104613e42a3844d0ce224de2c7861a8ddf1a54377491f850a4c9248cc30f0f2d23c622494d291c33ca40b7817d214521a619e90b290b70cf40cb4611a4a618440bd816d212d2126186921490030bac9f547f5862e1a1a3f1cf83036a3ba2359c6b30cc10e76168839c8ec745749cb46cf90fe1d8c4244675a0ba41840b98fa68c2342240b890b289b352d423844d185ca1b3a0bad071210205d482f44cb88ae19d2237c3091bc50d267e683491fa910bea3f93be869f0c04a76434986e63f72165d2c30dd601d200cc019113a0b2c07f8019064611ac24d801f09964b5426c841307da1a8438842cb903e134400c849b003e194426583fd0a9e0d2c1a6834f0826118c8a58349076211143f184590ad611bc3b8876f0d6e1ad4402882309f215dc165830b2916027c1fd85c70cfe10bc309457d840215f226cc65101ca0d22248d4df08e90e7600281c886930d341a4834f07660ec4308407b80f6464a00cc49709220e742b684cb0a9e126c1fe84970912006401187f501fe11d4400854322d213623fac49b10b61fd4327889490b70ff424d84750eda44c442d89c712b62654400816913a92006327880090b70ff424d84750ed60d2c1a68349069e115c6f1830927c20a8c1818851129624dc48a91010182104c4aa85b30c9e0ecc30844cb899603644024801889a452a265c0e3073a3a4424d8801073a14342a78497112a12242a182bf05a2001442d869d1f0621a40e484ca90d32554a4189d490b7225407e884509b211cc41bc45708b221fa26cc76b0eda1f2c8988837277e13644ea4845800a0b4415f81c890031944071839d1d211e3e1758691067d031e2058470803f007c07f801f018e2004227878e818f007c06380d901f62012394c50b0d1e51ca063c01f0f1e113c06342cb91c214cc47840c7803e1e3c22680c707fa11d43b691311052202c0b4c2dd1be5031e00f878f089e207a00fc01f003221a439480c7018a246423382cb08b219440b488e690230b6479242cb90922114428886105b2115479287370eaa317442d40c7818e3ac20bbc28f279d031e0bb868f0e5221a470280c7107a21e4422885110c2247c22482e105fe115420191ce818f21a4347801f003205dc06385eb063a251c4b0863f04fa0b2c32884672296113c40880ab1341258606c80ab12c1251e22c88690d1e38144a3912d0ed62254239494788b211dc078830b11ad247e437883d040621420bbc41102ed1ca64348729020524661a5834f08c617a41fd4905a25e46ba47dc44929dd239e8ec88e7060224520e0c86f129626744e1844903811fee17287fa90d321a408087e290d31a4c8c08e7111f60c1c43448fb88b2119c349831703ea19444738169a25a1dac3fa846f081205a2473d1d90f2e24623fac4450fea038c8a548d1a8721cc2465c68f1d61204640f88011022202c16e8455220118a631d86290e21230619281028383100c0e094c8917b100c055948a916f53244d0489d81c619442338e908f1f03943c7472981321ca244cc32303e922562248447131d21a618588d090330c7414685eb26e64fe23fdc293067d1fd6223880a8fb71daca7847a5a3b2462ca78478f8ca245023c4c65124fd1e06a6480ab23d91be62ca90b8893720643c0849b136a0b7437c449b90321be440c850d0c9e1e0424b84910912126c16c82db120a22f407d886908ce26ec3c4846113351e263c082a31032038c4d58f6b0f2e247c37391470faa3d144734781903204044a389ab0f1e26d43c487c90d721e023c7c8190a1a11844cd8e8701f621a23c4cdf313011e0624b84910912126c3ca8f2506560cbc473891f05f6082c1048899117a053c8fb4763803e006412585db015e032c82747478d2201023a1d13f2811198ea04913f0cc51ca61a4834f089e52ca37cc101128d1b4e16c8e868c1b0c0c30646d188a20bdc07546cf850a4b8a364c2dd1d0d1afe2da869985e2090a319c219063a46a2308c44d0799183616c93692779168e10a85d104b116262e781432131143632780e308a2452a257c6c91b9510be1fe84af088a10bc216834d089a0ecc40c8829101614342c4876d226237cc40f458987fa11d2286c2d705ba0b8440087f50a1a1feca7780ff0fc5143610c82850485142616e8f248a0b0bfc195450384320a141888278848b0494122450189f64492257c4af09a2452a279c3030ef512be2d184af06920d3c1e68501013213cc40245018a0213cc47d45018c9e13cc4b9859512dd12be1a48f2b095e001474b834b1e92182c27992eb22e61e1c78586411eea48a427fc17d1bc913ce1a58f49069253fa276c693067d13a618e8f6289b326549cb88ca89a3006401144cb8996262429d88c0899714cc29a88b6898b0b0c0e344ad895a447a03ac1b500e912ae18e934e87ff4d0c3e340d9895603641ff834b0692438c1ba90de81b30d241a583ff06f20364255c34906960ffc25384890922144431e8742894f43e41bc838306fe43ea1b8c37106ee3f22252c5b30989048e01a812287ff12441a5834907fe1294a5684ab1fad12961a5834907fe1244252837106fa12ac7e843ff894a125c24884890696126c25384cb06e20ffc4d384c51302150c4da85331fa5)))) (q (q (ReplayFast.packedGroup 6 0x39d2023c019009e00d47ba80311e923c2c0028e970caa194c21a843b09be011c447849f094212e479580cf0e96103c75f91bd07f601f41aa4047800a011c74b404f806a3dd40188f491e16001474b8b9b008f062475f8de51dd2103c01480438ea21b14378403580623d240028e970952010c7b08377008e3e3c1e9860f006a0d82023c0051d2e13fc0238f8b00623d240218f611e16013c1aa8ebf00623d240238f8b00863d841bb80a3816638e2027c377099e001474b84a90c16141c3c291e924de38e2023c0311e92010c7b08377099e3c2c0028e970ca610d4328843b008e3afc275804f224209ac31086091bca3e341e8817d0f1a49243cf404f803219540188f4900863d840238ebf09d604441bb84f5086a10ec7c783f107a6183c6a985a70c85011e1bb80051d2e12a40b88053008e3e3c3a4924924ad011e02980051d2e05c41bb84cf0952139ca8a860b21ba052c3c2824b23d21292021cde51e16010c31683551d7e00d40188f49099e001474b802906f6545424184e71f16011c983878c808f001474b86550c9e1d2c3a791a30f161dfc05181af0ade15147c1404380623d246f2837b000a3a5c0148f8f006a133c25484f50686041c327865100863afc925922907d6013c125804724be48e47c186f70dfa17342e491a30902359c298877e809f00c47a4837b000a3a5c01484cf09521944027821b0ba2073c3c691eb23cd086e91c85cd19d9073e0d784f507d6182c1bd80051d2e00a426784a90686041c32785d10b961e343a591a30e8a0484298822311623e0a027c64f0ca2359c2e78cea808f001474b86550c9e4a340d783bd0c9a3caa021c0311e923ba400c837b099e001474b84a909ea194c021922901460fac2b985751f1611fc7c1404386f6001474b804700521b0a01ac00509fe3a5a018c49b009e3d8401a80311eea49dc1df8e751caa03446f240319e16013c7b08035000a3a5c25480431caa00c48d187870d9e3e3c1cd8f8b099a13d432a864f077a0faca8092c71f0500c60028e970062194c3278121039e088c7c6863904cd010e01a804f077e3d8201ac04f1ec21b3c7c78f0b1e5600d46f280431eea086c73a91a1073613c47c58ebf1c72374c707421b81a239540028e9709660f047c692eb22ce09d2021c0051d2e138c93b86411cea1b2c77480431f0606d437640359e5600d47ba83811bc900d60028e971e5612cc01a804f1ec23c2c27186410d963e0c77480750de646941ac838f1c1d013e3678f8f086a0b1c166843b07fa013c795821b1cea0fd41eb8daf1d7e0a0c129837d19c5086e0278f2b04360df61bf8de48437006402b86cf1f1e013c10d8f7509c61954329837d0f12127a1bec3fd085a10ec25b83c48437001474b8f2b099a183c1be843d23c1013e02784e31eea1e44367804f09e2138c10d80571d7e0f0c6f2421b9f1e3dd43078ebf07fa10d416382cd087639d41fa828307ae094c67e80d30a1a190a027c3fd0d9e3e3c0028e97086a10ec10d8f7509521e743a487850ef21f8c73a83f5009e36bc75f47e38d9e3e3c10d8f75000a3a5c254879d0e921e1c8d180571bca00a43bf83c31d7e044437d84bf0fc50f0e0028e971f1e3dd425487490f0e468c014812104461e143bc84cd07fa3c2c02280d72532395412583c3007215248c6864301fa0a6a3cec21b1eea1e461c18de48437006432a86530972086a3c4c01d1e16223c4b18ee9081625ac1478297018a259c49693f10406236a367cde5249e39d47858dbf01aa3d82286c3c31ca9129627386530ca21e7430483d106ce0ddc3348f7489373ba40028e9702f2379224bc2bd228d122618b926488d30dac950434d85920aec11f41bd823206f209cc019098204e21a5c00f2461070600c94931c19036616c94d8803f1a7c3b94019803e0d2c24d81030382038c227850d0f12118400c80d9094a215a00cc49b03820d2c00f81030a1a118422980e3089e1e2417b8019092e12241fe841324ea472c312863f08ea151c3b587cb069a21bc405886103463bfc367434d8696007c08180e3089e1e2424d81c10a1a11841fe84750ed644b41a6881f0f96125c24482f70826472c2a3845311ce53242db899d1b9e238a1a6c01f12b6214448c893e83830d2c00f81c1113a040a1a5c46911e9070600f883703820ff406c8931107a25a20e0c01f112a20dc23881c10ed61db44ad894b12aa21443e5913129de373c03c891511ae16dc45741c1906e007c00c834b069a11c43b5912d10f20e8423081c1103e1e4445b487990fe346c43c496f85ba4ef24aec31f03e523d600c834b069a0e823c8c30105ba40048e785710f2120f64b982dd2202257240fc87f29922692405c87f1b9e20f200fc80b093603fc4b7883708e61dac3e5881f003e006447a887f1b9e485c41e48f59016126c07f896f106e11cc3b587cb225a207c00c834b069a23d4471830b1b9e03c405594c3134923d600f8019242d238e896834b069a23d418793e10f2e1184471480b8936111c080880a92df00641a5834d12dd207e080881e92f71dac23a425f842a097a4b7c4670741247e188891e92c30a148d8494788ae373a417c30d1a2d1e3e18b878e9053400ca2d90d4904742440f290d2900b02a423c47eb8d22472200fc101093600643f5881f100a03644a3882f003e208c20994f108c6) (q (ReplayFast.packedGroup 6 0x41ba174cfe7036a3fb20b7c6210c720ce4a4b82e502de220417488a882df525c318816f0222043c0dc867482df0444087816f036a19d20b7c111021e3fac7c8816f1fc918e60898017022a4d62310c05f22b20b94310833b0c720ba619c82e90c8519be33a864d9f6605bc84446438222043c33a81190fcd18e608781111152451410389068c43044408786210c630ba43f2462186720632307c113022a0b9ca5794a905a9182648389bf0b2a2702302c9ad120216544d84603917e4e5c4c245ff85fa0bfc46745e58612512c79a45df8b6644da2e5c3f107e6171c04f93768b931f2435c94d68b7f118c9e145a7822a043c7be45a581c6193c17b91588adf242c29a89068ad31cbc20a925a8a63230c45485951189146e2fd92848a2f05ec8db450d824e0632283c14f236113fe15e82e50346071c189801325fa1304712915904ce485a278c3711f89135626a886924c2418226ad30120ea05fc7d344cd831e184444044c38bbe03c2259c72f29ad103e68080fb1602040466d8e11191a0b64a0487370eaa103a254c3011bfd12960fd87be893f15ac90b449b880611c2246c0350d11103e207847488ff17dc2f98032887f03ec529443d85ba4dea1ebc5e90b4a07141eb4139834604e221dc1a3086b461409cc1ed22ae04e40e3442d8a564b62207cd010812339a1f5c3c91c120f121ebc4630d090f4e22893991b620e3c78a43c3a3da03c21dec59529c107162b2855f006500a6014816f008a1d3494c41c38386071416a439d89c2162c019404389ba010c3c6411b891a0a2410c848f0906046a1c7c2f5285e4e748ba853f006500d627391750a4200d21bec5870c3a181200cc0191c3d0dde00c90ee810f0064043436780324ab21b0c0191d190d5600c85a685970064a1042c7803248ea162c019282909d600c942284cf00642b4425f8032383212ec0192119094600c8602846f0064345421b80322e62108c0191c89064e00c8e6c82fb0064784417b8032382a08fc0190a35046e00c8dec820f00642f240cf80324fb2048c0190b7d020600c8090809f0064905404d8032480a01cc01923ad00d600c866e8067006424f402180320082018c4630bd21a12009c04f002600d401c803307fa00c4312863105a20b1c0f6800509ea063c166827b009a0204750864f0ca23c1c70e8ec504a2076c5b88b6f16d62db422485732001020600282cd057e0904327865116e62e345c78b8b17123b14170857500f7112422b86b2807300e401880330102195421f84350ca244ac1d0404fa9fa00c201cc03129fa033c0198031010200e42a780330062001416682bf002618c412083fd006a13d4327865121fe01ec5c08b8316f6115c2248471009e378c3b68b7d16a244c43ba407b89ea43fc318864f0ca2041c762811b077e01ea08dcba3174a2e745cf82e108ae15d410840cf802600d427a8005032d02066d7841129f900e616882c703e500ce0098033007200d2023d2dd04fa058201cc4f521fd00ce00c8047002605f408880330df6130c0c980350236001416682bf048213d40678647194a041c01c8059087636bc21a83f501020084168938e819f004c019817b249e399406a8dc08067004c0678019006a12a4009817d0066064c32986550222011c08f84c3093e13bc0bd8f071de20f4c1b0411f803200d4254801302fa00cc0bd8047032604440a084f5000a195432982bf086a1944166843b0482047c25f849f099213bc28383f10c8e1e146a98ba11aca32948f4845b02ae3bc49478ce907a60c2412f411f80263bf40098035095205f401981931de248a43c391a3023e37d20bdc0131de9011e0c9817d006a004c10d80cf1dda00cc778804702f63b12019c653086a194421d860b224200ca023c4a9008e48a210dc17d006a004c27a8005032e09720c9c0350026064a0bec035002605f40c9cef5070637020bec03509ea004c0028193009a0afc21682cd087605f41208b77020e3b141e2804f16aa001473f81b524ba3bf20e7c2dd1c063c820bec03509ea004c0028193009a163c5cf8651174a193c5d182bf173a11240be807923de2d54295839c82fb115c8c1411b82363bd20a6c14d02fa2f6c2998be082fb14ec29a8cac829b32c45f285371991033e0028e7e806b033c018814d0062004c329864f02fa052c01a864f0ca605f40a582c482fb006400286550ca60afc1668241294618bc0be849f09ca063428c417d8926145a0a5c62f2609041e0028e7f1e0608a472140cf80263be2059c0051cf5028ea22873080fb4d8c398405382f605b47574051906220e40fc8832809f001416882bf038d011e06787868027004c0184035885a10ec25c941306b900c624d804700623d2401a804f1ec100d678580311e9200d47ba805103123afc77484dd1c1e4aec71c4051806a3dd498d8f0a809f0de46f24047806a3dd40188f491e16194402383d100fa013c75f8189046e2e94a898ba0809f006478580311e9200d47ba804700fa19543298651009e3e2c26f8ee900a2127c029897480fb18ac3208f8f07a63d82029c3d10ca619442ff951312d501460028e97097212d479582cb1f05013e01880a31e91011e01a8f7500623d24785804f008e3e2c26a80510ea21bf403e8ebf00a6491c774407d886a10ec8de83fb07e618b41aa4051881e0d9c75f8051237a) (ReplayFast.packedGroup 6 0x740b88291018a06e4028845f03d2221444f85cf015240cc0ed81dd276507a6088810f03d2173c054902d02da40ca0f4c8c303f223b20dcc111037207a42e7887111da0ba60a180a9206107a608890912082050c0548838837320c444f85cf015241020b8c49d02de0c5c18884930c0206c418a811102e206e40ecd0bb206e094c84441b9802e52620b8c10f02de0adc07a8115047e127418b8311092618040d883130222525c0dc81711186162444041b98222043c47688850b9e42640b6907a82e307e40b841b181ea05bc18882b7022a043c45581b111160a4411f80990fed06c61888313119e07e4088810f066e451207ac16f06260c44245849d021e03d40f48657037206c42e281d9115623dc467888b03f2046483741d9837205bc189831703b2243c29888c883b3122c24e81e90cae06c42e2816f062e0c442498601037203d41898315021e076445288cd11da221408c85cf210d0766245849d0cae17140ec88311102227c44380e108be0b8c26641d98222050c84790ad03f2173c46141b1837207a432480f502de0c4c18b831505f60ccc0d888c9115220cc45288b911020b8410a80e108be11240a1865f05d21ef43e5872303b219ea0d8c333037205bc18983170362243c298c8f30a62228a0d8c1e905c60ccc0dc80f502de0c4c0d888cd110a239410a811922c223c20d8c3330362050c0fc82e981ea05bc0889093066a0ba484741b1866606e40b78315106206c444342e9866606e40f480f502de0c4c18b831505f612642498111021e18bc2b6861105d220c2199c1b901ea05bc18983110222043c45588f7119e222c0fc811920e241bc19a862f0c2106e60f4865702de0c4c18883170932124c2458333115624ac467856d124206e42a293d687cb41e485c81b521d90cce1f2833301c207a407a816f06260c4418b82fb0a96117c2ad8603115222e445f82e11b9e11249a946038c0607f4483455b82de0c4c45288e5194e23a21f2c33301c207a432b80f502de0c4c1888317062a0bec24c84930ab60a5c2b693ff09ea152c17488a511ca23a422483e48a9726dc487854b11910ba624c848b0cae1514070845f05d2180c483856f2195180e10a860285d30ba445f855921aa18bc868460385c2192424c8493091612740cd94450e561f3c3e488f11b9e269a2adc4930916127430085c521ae04448478017003a094c062903e836305bc17d81b0866705bc18a833287cb14d4899433382021f7a0f4c16f062a07a41898839106603d44208311108e14c4418801d002e031419981fd10d50cce18a8311108e0c5c08883332112124c9ff90372172094c85d861f275107a60f483e48a63044408781f90286046482d43e582de0c5c18988f311920f940fe89c487cb0c5c188892b0152007400b8315018a0f920f4c0f502de0c4c0f488a506220c4c46788cd0c96038418a8017003a031405485310dc24ba2298c3110626233c10a82df05f61c5c3558ddb07cb0ccc81b41e982de0c440f483e50c1200741888017062a031424e83170926180417d85311212173c0548333209d14c632580e1042a5114a2688c287cb07a432580e102de0c4417d83e528ba2314a3e890a87cb517449341e988be05bc08887cf05f619ec19b863081eb05bc1898311062e0c5417d81e901ea23144e8890b10ea249c0d888ee81eb0f940b7831306220c5c17d86490a62038422c80f5121e232449588f305c2066c10a86ab0dc2476207ac5310c0605bc07a83110626233c18a8017003a0314054833320a103d61f2853108b2180c22480f50c1605bc188831505f6041400b801d0c4219e49df8dcf0b06134c2ad89070b32031431c87d90eae22f47264639822218e48498253208518e608881dd015240d2318c54f1052077c0ee8ffe8c4314c40b783111eb2182608087f68a630f940f4816f06260c4418b8315108221ec4238457107221ec41984990926122c2a2856d10d614c42ac85351eed180e19b816e8a970b8c324892b138a23cc10a8079033647ca298c21505c6192417d819b10921c8c3de860287cb05bc1898311062e0c5417d88b9136e219448d88e5036224020f4d45d01e906c610a80e10c9651143708f3481eb05bc1888317062a0bec07a88c91152230c41988ab1172173c9a594490fa103d62c783e502de0adc07a83370cd503d61f2849d02de0c5c18884930c0214ac07a8101104103d62c782b726a20c5418b8311062614c417d84990926044419a86830362243c49589c510f623cc16f821503fa038422c819b2176422485b8ec3056a079412986e701e906c632584570362248447b8847119e07f46e782df01c2066c11387ce8363115c08785cf26961f4c38581e91e0a06c20f4c111119a241c0cd81fd104607a20d8c5cf05be431485d81b120f514c64db886512362394310890087cb05bc298854b093a0c5c18884930c020c4c18a86090cfa0b8c31c86430a6a03841f2863112122734476821508be212233ec9d1121621d4493867d11dd190e491859511ed18e64388595108118c62ca890f0b9e23da310c2df01c2117c266c19b218906ce0878e971dd206cc70742d38522525a0b8c0990fc9014e088810f00a63b5473d81711d39014e088810f05a6014c7454339881653ba0b7c01302dd0ba6088810f099906e64938535124106de17481b9036e))) (q (ReplayFast.packedGroup 6 0x220410588be81e703cca0445ff8dea077c9df41e38b9e078a038c113021e071a016c02d00e2479a2d3c215242511f6249848b08f91696088810f0b3319d40b681791f591626307805085d3080c174456f842a515a2adc3130c1d152e08890932086436c4148253119d141e21c839f07e1120611c829a837313e40dc43378eee1ae489142e988be1ce46e742b58ab23b2a132c4fb04c749ac9df4225818a23e210bc5990b2612020d9c449117904761cd83f0820b0a1c28340c5818a206a07ac32525c903ce39787cb05f1031e16e9408818b209416e8815018a080c3f693f10fbe11648808806818b209416e832f0e6244c46f98806804f0b743a1873a803745bc20040178222043ca4b8027002e18dc0c8401781ea03ec0718027292e014424581110226127408780170b8a0a6c32785a505ee114413182fb04ca0c7418c801b05d203144d68865117224044db81b311ca038432591bb277a117c98f819b132e1cbc1d387cb0e46118433d83f503ca0f0482d82252035031600b805101ea038c07d8027091612742e2864f08a2525c08982f70536098c2d282fb04ca0c7400d82e90b1e031415a8870818b014407a80e301f6005c013848b093a17143278451292e044c17b829b04c6169417d8265063a0c6400d82e906561cbc3e5912d0e62092c0888105021e038422c847701e6012406288c30fba24244e688ed1d0e0284325938b0cf607eca22807309a6079410b85dd20b61e9c08e86a6818b014407a80e301f6005c013848b093a17143278451292e044c17b829b04c6169417d8265063a006c174832b08b21cdc3aa80c5018d0ad619587330d6a0444087840b2832186a063c99108165362062c447018d006e4a6884d12ae46ec49d83a708c249cc1ca83fa802f03d407d949700a20a1c00b894d1222250c4268933081602a418384472915005ea4b802701ea0a1c07d858f0022005c00e801b018a51e415a8865117226c4331897c856b0ad4195872f0e6244b4898946110ea249c0afc45923b103d607a882102be16cc013415fa92e03d40af82951041057ea4b80270916044424e810f02be064207ac0270b1e525c028848b093a182c07a85c5050e0cdc3fe441988164f9a19bd48f0fce1fdc7928731226220944788814862b101c2e8861683b303940ec42f9a5464efa07ac33700a203d43fe41b3917207ec47240f580a2525c01380f527e21fdc143881505d20be207ac60b0496170414d40c58b82009e07a802701f62052013c1b30c9e03d407280c505e2456401393db0ee50316013949700a20a6c06282e903660c5407a831b0b4a4fc417cc2f90a96030420c454b888e201a20cc40110190be63bb86b906560bfc3f641b381ea03ec07a80e5004e525c028841905360be418d81d922b21a6c0d987e6883303d49f88315018a525c14385ff291e0ef619587370eaa53c218ac0f5004e03ec41042b586020bf442341b7a0424364114907081eb03140db8027292e0144081886501ea1a842d282f7062903d6438840b1b6221d42248d1b10f603d443881110536210418e91db077a171ca3841b7818a009ca4b8051036e230c18089ad0206116415a89c91bbe14d44df42b585b60c0407081110b4a0bdc22886710a565024261872f0e6202a489687cb124603cc143831d063224244e688ed0c964efc0fd819b03ca089c84741b7804e525c028833708320a6c0db8db1056a16920dbc0c505d2009ca0487310e6e44c43aa81b729e226c20dbc10f0a62240445c8605036e4792298c45908161336224847088330cdc07ac2ef01e90cde02881028667101c3c040c5804e525c02880c51286213422c894d0816040c1998951089253bc23889110eda0a1c898873b11f10cce17b85a51b620c5607a829b056b0c7434f40f5822a043c7154027a92e014414a828f01ea22b447c8027109a031607d87fc804f244410a8943002e0074076830708b202a406291d90dc21b8c37386db0e3e1d7479c82550b8e116407082df02d60414169893b117a100c20c841701ba036c15a944507b6009c045819d255d0b4e1d38411253d03d6a4b829505d20a3c07a801d002e031416988471d0e502448b872f074e10442df8da712550b4ea4b829505d20a3c16980510206007400b80c502220bf4792872f0e6244b43e591310f8221044198215062a20e419980af10ba0cdc2df887a866f07ec10a82fd0c9652f4a2282531d310c56088831510f6115c79e433383f6066c72f8e5b0e450c5619085a510ea01e443542e985b20b6c45442d39202246c71e886505b2535c10a8e8701524af43978997098626dc2f4841f03c24a1447240f581f61f9c07a949705d203ec14782d310290ba600b801d0e510b4e16d93f112ee0cac39787cb0fda206c4a3882a81eb0074a4b8011052a03ec04e80e500a21264245810f05f207642a2869d27e203d486c902120e2433c114856e83d3192c0cd855904990766328832322b106e619587b70c3106c622c817185c644020b7c209219d03d607a88a511aa082447440f581ea22b410188be81eb07ec0fe894880a3014407a829302de0adc2d34051836203d40b7831306220c5c18a8493002e007424e860100a2232443d88f302e2031408881d905220ba4451417183f20b4c4514051893a05bc18b8311092618040d880f506260c5417d8111002e) (q (ReplayFast.packedGroup 6 0x21623b0c0fb10ed1d6e104832e8de311fc1a1834708aa0f6c3ae876f0de220b446c872d888e2022378c45506860d1c1ed875b0ffe1d8435c832f0e5a2072374c2030de11696226833488ff0d0c1a3845507b61d8437480e10b4a03c4158847f088e202408089348fdb119c19a47e7902e1f8c2d287e5820225123f1c0fb10cd1236144848c8f6303ec42747918fc24afc3fc477f81fa217a3adc0ff0fc111fe1a3834308fd1d2e2f8848a8c0303841a3834508961802354c58f0f09190e1a083450c85169622e85a50d525322396c20304121bc63f793890fd11abe46f93891169190e16e844b0c851a6605786c28cc70a9490046438a661cb46f9447f88fe1d6c1ed4637813e4d82301c72f06551806212872f018d17fe18084c28b4b0d1c1a180ab07b51626172920684a7036c88b86168053094c014454b881652da28bc20b065d12760a780f2893312648818375221912661c0837b21f9124e89687cb0bfd123610c8698802300ec22780e30021122e01d8461089e038c20883a707e200461b6801324e60e241c5801088ff0d141a3872688fb113416543d786320a2c9e643d3806e4c8a1d5c7370eaa115c2248472871f0c848af43778d261fd21b3c5330f610d8629092f886ab148c019401180221e4219ac01109190b2e0088642858f004433142c580221dfa13ac0110a2d071600881c484cf004423f4035802200d212fc011071d097600883d284a300441eb411b8022046a0e0c011038108de0088376810f0044043422980220d9a112c01106c107660088354836f0044165419180220b1a0bec011058905ee008827482f30044133411f8022097a089c01104b904460088250821f004411b4107802205f2067c01102f5031600886f08123004408f40818022041a038c011019d014e008809080a300440404039802200e2019c011006500860088020802f0c8418e81628023014c00b801102d611f402880110222043c7db4051818a014c028801100e2044a029c5a50021014600b801102d6124c02882e702f252bc357805282f3005c19a8588822b05e47d840f782e63ea200bc7e7002e004407b80c50227081c4a440f7802e01c600882050189007606980d71f41005e0088111021e4512008c7e703221d2c30183ab002e12642498113093a045408180e527e206dc00882f50c22076418d80f70ada18042a54011836e1d2c0c886030756005c008801d00e20bb404e9021021e41c4245849d0b8a08a411241b78e96040c0c886a101ca0eac00b8113022a4f6c308419187560444087818d0756044c00b91510e961f9c08781c705ea0894008801d013a04440c88603021e18f431b81b6845308a486c474b8756005c089810f0c09180e1d58017035e03122adc5e91c290eae1d580fb0fc90eae1d5864f0c06223402885890ab60bec18b88851122226c4518897088e345a301c83102221fdc30188a30e9603140fd80f311091d2e41886031146117c3fb830102220cb439787cb05f219ec44285591135180e1d587f710620c0408887e3065a1cbc896874b0d1e180c44b9093111611dc1298df721b617a4449474b8e961f8e3f6889a8e9720c444b874b08b2227c3fb83010fc51fde089810f05b6220430287e48fdb08240624603863a180a1d5c8a110621f9c4468301112e0eac3f6888126f2226a3f6c1af018a10f429594af05e61f923f3c113021e49e402847e38816473a3efd1d9225e448a3eec44708f11f6635c94ec8c07476c2f58f4b0c0500b6032802c8f6f0bf49bc47b1889610f20bac8e102e91ea617692c88ceb027c8e9464d889210f22d2c111021e19d42d2864c8f4f04a488d479186aa1e423cfcdb50a7900ee1d3841108c20dac01d479d85ba4af20a8c15103e11e462278081226d1a169b793c70d0909ce139826f05a90026024806500111e2e26f922a8f1311242ca87b10e751e1e2ca931d0d891e1617b94b08ad3079498987a91b8510ee18094ed0ad24de215fc3190ca60afc21d477f858e23723bac2f50c9e0c640d182bd236610ea3a8c4630bd21a3c19086888e970c0422383ab299a0bdc3a591cb25b22eb45bc840b0e9f5374a6b474da04603447de474b888e0eaca66844506021b4404c809716f2535c3698737174e1d541d3847507fa102c5d685b30e93477c1e24507863a4932219c4330a0d070e00281c28e8b03947a047438d2620620acc4ef02b10dc61bc83708e730b046f3468b83fa1a2a395c0051bad0e7608a839c8bbf11342ef472985ce4c0a37ec31112c118ce14486328df712dc72b41938586064a37bc40f14a5089e16f82268de3193c77946ed860a385a367c2ad267d0936325824c8d8b0b7ca2146c385b24c32360c2d927e91ace183944c858b0c7416246a7896a510234dc01125e91a2e1718eac82fb0a240be4683896a1b022cbc3110b2d19f61838f388cd70bd48b542d1851a44a211bc31d046d064e16881928cc7118c23f86888c87118c246c2eb062e1a4424687ea8c731a3c93a462fa6321cba310c3170d2607d230fcdff08e1180e0889470818b180c089810f24f20312307c6312022076c85540c58c06043c0e586030226043c30780c5056e071a062c52b00be044c08a80c50c23193ca1540c5821e044c30280c48c1f180c089810f038e0bcc3fe460986420b52302c2f3038d180e02888ad002e) (ReplayFast.packedGroup 6 0x1f8632991b28f3f0c0c1808b388ecf160c2eec5dd0ece1d5a04bc3010f3d002604b8008842f025c10b4591812e1642358c0970d611a8e04b86a28ecb025c3b24757812e1d5a352c0970d491ab604b86ac8fb30c0417f8ad88faf47645274227a2621924a2991f10836089a3e6c2ff18e51ece6f48e37050e39f2065ce9b228e032a3c8c791150d1ec617091008f3f0bf457e47918e7628f23bfd157038e04e410f81c289570a2c25547618e1e36323aec4fb0afd1d2648f94c70df9075637086e30d561c7c0ea45e1a8ee4762088c68f273a1a242f081108e3b0c0c101871c87570eac140472d84060bfc8e8472784060cba374c63504bd093e187864b01c244b43e5824f0e451abe027938e826f04dc998879e8c8708641438ed28beb0eac8dc45cb85ba080c3e645c9886649ca2c6c09f2649148e18e85fb013113362af82c684530bac114425184a216340e244c383520642259c0890bbd10f61d38da6884b0c0c6e787d90fad0f6e27d811903050d5618e85f50d190d1e1d68e60868b148c8ba43438a8219c2158c3890a7e1eca086c533040610f204cc4670999025e04b8099135e043420689648133025c40b87e3012e205c3f28099012e205c22782b111760d0617980ea85630c0404b82b11366205c1a08e11120612cc0708649068e0d14393842486830c0420a93791351026604b88170fca025c40b809906021f8a07cc46500e203e204cc09712fe025c15889b3013214cc4d44099812e0ac44d9844b012e205c04c8903056226cc2e494528563025c40b810d07fa00ec4cc8097021a10144b24097812e04342048802806b19fc01a42ab896e12d43c242a986da407a04bc2a9021a0aac04b82b1081225c2158c3fd05ee18e4201803b1345025e15582a9021a0ac4201840907fa025a01dc2f72396193c22780e3074e122c01d927327f6178c1aa409785ee472c2d9844f0da2025c4af83a70e910ac622b83fd056221dc07e89530606100c4cf83a7116611949fb890d1252085400885ca85630ac4201899e85630ff4157c3a7091600449ef901e85570434204840b12d90aa608682a9081203ec42a42a9889219241a3834501c21164212872f018e0404204892e821b0aac08682b10552040432584490682346c3d842a9821a0ac415782a90dd2217c4bc864b088e0d02154c2a902020aaa154c10d0562115c1a18953131a111c1544343821a0ac415584c307b60c0c04484510c9e038c1a183a7066a23f4a6b872f0e661f2c36d94bd01b6171c04f846124e60fec1c5860186da01421a1c44706850f6e08682b10c960aac1ed893489871b4415543db888e0d043d842b1821a0aac15789990c9603ec433845f0202251415889b30c0225fa158c44f0202251407d8867061e117c33980e30c9e0bdc19a890305b2130ca049283013e1cbc2a787cb271649cc2e3838908d2122c34f8228821b0aac157810d07b60ac44d9899913723b9c3f1845105962514180833512060b6419587330db61b4423180e30112036c1d3809f0152110c48e839f8bf60e7c78e433581321b42158c2ab021a0f6c32182b11396273c155833501f621ca19ac45101c6118c32783a708860b2c4a786af124a17ec78e8335013e0e7a19ac301066a522a357d4ef066b111c4c542b18556190c1588445088e04341ed83350e5a24d44c989870a96080c10486ae8e5b0b2c4c94335888e2632158c2ab021a0f6c158810112a60aa422c876085630aac080864305560cd44ac84510c9e038c1a3834501f6213c070845925c20ac4a45809f08c653bc48985fb1e3a0e9c221839f873e0fea19ac2ab066a0aa422c80fb10da53741978203041220ec9c48834866b0aa422c83348dd303ec1554643855e0aac08683db1346267c321893d01f6217c22c82a9088e25e2321c2ab08ff11443f643db87b611fc07d810110da213c3218858899b1a8434443db8e4e26bc07d88670202251418082dd06561cc4898873b1c22240a086c2ab055e04341ed84cd0e5a1ba44cc862112891ba632484490dd224f41a0877e8e5b267c3108952899b1334374899e899b13344bf864313511bc604f85be899b11fc26686e98bd2122a266c0fb10bd0f6e4dc82ab021a274c23f833486830d1c1a280e108b24b82086c10d28761a3c4c9433581f621f2086c2f706820d14a1d868f1372111c8e5852b07221d4c08642ab902e1cb440b82ab08ae192c1a3834507b60cd407f87fe87b7205c155834388ae0aa219ac3db0fc10aae157880f102e0d1c1a18345105a118c37487e101c2116415587ff062e0cd426688270d221a249708f4707d23d7a266c82d055e203c23182ab0ffe0cd440b86e90fc211643784335902e11142248335104d0aae155881c88ff116426642ab905a205c23a87770d721ba43f08817069e1fa4180845927121fbc101832d05561cb423f46e9903a03fc3ff82af101e205c06084750ff21ddc17e86b929da1ba419747278892112c4bf46f18c9211fa266c0e1068a0d1c32484490e4e1db4266447f868e0d141edc0e125c10abe1ed80ab08fe02bc04f879085530d1c1a28471055e1dac15582a9084911fe07d847e8037112400d873a88ff1f9c1ed81010156213c22a8e1110860b64157844710b10abe1a383450c3e0abc15892e087b71f9c1a1834708aa0f6c3ae876f08e2111c378847f01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe466a2882f1a7d0b3e167855b08ca17a41d3841102390b3e00680c1059e03eca198898859f030400683230a1639f404c83ed0d420b3c1a8c89f20150036006888706a20e4407d80c112ee1fbc22b8a29088e177c504847305b637fa3f7c0fb14690e461a888870721107616d83bc872303ec0608a351462102c51494a114450d46443800d01f603043f7889306a2115c1c884471426109453d4391905e230c50c435185fe287c5408a5915320b6c0cd84a5088e14dc396872f0e62107420f84210ea61c8c1c8821506a2291c22688209127177c3f7c0c101f6221c0068893153a2a543f78a7c9127152c20588b90406111c54c93e70ded221e44980fb104e003444388b69127003417f882701f6221c44982db094a0ef439b875508ea102453848939432286c445c2030a95221e072844d02be19ac1588886801b0034062481588a21a7c9cc88931b61003607d800d14ba111c45243f59146327a006c00d018b03ec512400d904e003406280fb0a16030404f8a5d079211d42058a6487931dac3b8871b0d6e29241828a63141e28e444d8edf2275031641382cf018a11d2167c40908163462062c0fb104e1dbc36d86b514ca102c285809f0fee036c044864f074e113444583c8801b0c8c413846501ca03ec28580c100e2027c70d82cf053600340628475102a237a062c2f507fa0fd4226815f0bee0ac406248158ed61c6c52489f9060a205246fcc9b190a2dd41008e72859f0c8c038809b064601c409782f5038e072c1648541048e199416748db81f60ee246bc2db1e4914ee0fd853b0c99235616e83bc919b233454b88cf8a121bda466c2030502448c52b48c99466142451148c583fe0cba461c2db03f652e245fc54b1177080c54c48b98a96080c53d48b7946228bc50488b58412152a458ca2310222882457c203224522b6a688a669157299c53293c5147122a627c9124914b298c4178a68914720bc64d4899913229a2450cd3d105e350a44fc7110a160fb485081db218d226e29b889a894b0b6c252489d8ee21adc8cf8b08913707f42bd48999492106453248978a96303244ad3991b621144449c4bd10f6151a448cc230a66309a447c54b1af5089611286d0911b4ac4289488b81ca0fb41f18887872e3852155cf6f055521f6230917f10fa407a1e6d3150799221685e909b02e63f0a440c46323b61a12134c83b08c20f5494e826907f521fe41d846107aa3c742758e8f10dd21f68bf949e90f71954934450d88c60654310850c90f3118417386910bf647f41b042ab85561442014c4db005120a60bf81732145183e30788288f132a7c3c48a4690ef10242058c5e8adb013c0e344df8a42137c2b64875834e3a02266c317099921ce135925490e349541f8809f07fa522a437c4630cfe0fea436c40b1afd08868ec8cec801f003c093822082bf193c0af44cb8bf61bf20afc44d24e503e62e3854f099502e6551815f16c501c696a80b901f20e2c038486b896a4c5a10ec21d0ff1219e2318f1c90cb0cf47df4861a78a281242fc3e90736122242ed219232213ac950485790ae28c242ccae1159e4f1456f482b88c6386c0ca850d9ede20aa006c00d0a1a48ca42bca330e762882286c50d01f1213e8bf884e8a1b39f42864855839a20d42a14851a32220aa427d24510570654415818c8f73118c3dc917f2225210625e8840900f201c828484d83460b9c9b39168908f120c96b484395aa11e461e40e78626068c1739169106a04242a1408381ce020a420d311039520f60928e6922a120ee8bf936f02c24f1c79646318c62378a41cd0c71fb605cc8504361906a07341b08542906f2ad4551882f155d20d60e684c1038d20ce224844718cd1ba605d804f04e509460fa82c1006217a49ce82510dd120861d3841125a50b3e8ee87110be6071210dc4630a7e150410d82672381013616182cf034e208402691fc90630e9c1f8805724810d1618182fd160d03161a280c4905b118c34791e28bbf10441d3844d05ea16cc2ef92f1239520ae25d8510904f1a3c44c482585ea11342308f1d0abe159401c85b18ce24b6c3fc42b185ea11341d384610be617dc33f87f9056216c21fac44d074e11841fa83f107d60dac2de85ab007218260e282b08b6300e4338434385ea16c41a145ed8ca2068c304458188b216021cfc0c3068f118c1cf411388a20bcc08985650f0a1fe401a8346846f118c95083a10be617dc1c487f9046d12665738b150e762c4a247c0c30176008212fc4510bda126412f42218442123c0b34823850e4c92410c2190bfa0062119c005046501c605f8071009e01a22f1cc9f1a864f146a244998bc61874410434989320d2201dc411007520863fc8784903f0a3c0c6481d874e004480f481ba9ae333a157c411055d20662e3848a902f535c57846ed8d3e36c22e7c5cf0dd9205610a814304a9203e9b793c7091120360e381cb096a4c2208ac11520bd202e2e3940703e12026092915103961994734480781a24092401d12d05b2415a048d39d0121179e347939d04be50bc08f85e729b51ffe22887fd8d1e1ba23fcc5410a7e00ca3fbc58f02263b6c30b45ef851e16d42f747ef888e20ba2c5d15f04e2162c94447e9890e4a1a3e6c3030f991d96542807914291ab635687648fcf1124239916f272d1f961fe8089230d1f8e2cf87a30ead) (ReplayFast.packedGroup 6 0xa042a58d0c810f0314089808703ea3192043c0c5022600d4018830108b2102c1de847505b60b643b58bcd185a28a489680f1013e021a089c1f5018a00c401a81d90226097460581fb111d097618084590406152c44b8a7d19ea1294071872f225a0e9c0af80f1013e0d1a089c035006203140ec830108c609746798d7b1e3a0ef416c8cad022629ea12ec2030a96025467a41d988b21f7c8ec8203225a1f6c6bd40c5806a00c41808459088e11cc3b5912d01e2027c2df80c50062116422384730ed644b401a87c1060203c404f87770d72076412e85fb063a0adc5e9841d18f90ade18094d7069e2f1c197932504160a1c5a7425d979253b462141d9818a00d4018830108b2111c23987770d72535c3b5912d0f8203c404f80951852021c51140c5806a00c422c844708e61ddc35c84a50602535c3b5912d0f82076441680c517ae481450641d9806a00c422c844708e61ddc35c88c5094a0c04a6b876b225a1f04078809f03b209742fd831d065e080c5f0882316b909765f7888b17e107660188035088e0c0422c84730eee1ae4a6b876b225a1f04078809f012a1bdc101854b14aa323c043c113010d00c601a800d00622b5c0ec8b2d16520a0439b875508ea102458c41d983b2080c59441d98a9607d45954031806a003401881d915c20b7456e8df30f8e1d5423a840915a907660fa81d915bd07d634781f5056e18e20eccadd0a96082455b81d905fa025456841d995ba152c1048ab729e21ddc35c876f0d6a082c551840b08c6535c56781d913b500c601a800d00620972354c2dd1bfd14ee17f853a84bb0bfc354825d168a14ec563425d85fe080c12e86f115961ddc35c84a48d5318d422386af0f4a2d1435491cd235d1e9617f825d296a1bc623a840916411abe17f820303fe2d1455782dd0d521db43bb91310d72514c32f94d70a56163c35d8aee8d5311d4326c409163918d617f86010406152c12e8b488c032d1446a8b428b97080c12ec5330c9900c601a800d0c02118c018882d1e3a153c35482030a962b242528e59113500c62e5868f006218d42af825d0205172e35482030b951aa65638b4303f6152a300c035001a025417f8463018a180410181ff155e2d0c20583bd08ea0b643b78aef13d61ad40ecc12503b1180606285cb8a96094439b875508ea0b3e2048b1e83b3044c0ec8efb0c0909462a59123160500d60068035286609446268ad308b211cc3b5912d23b230ec8ed845918ae314c35091010f620a8c61580f1013e18ca128c03528660034167852304a20c2c22c847308671dac89686f101e109462fd82510a450b3e01a9433059e1164239876b225a10cc282455b88b250cc239876b225a14143b6913123b214f666f939717cd14168ec8cd4886750cc22c84730ed644b48ec8cdf19b61ec45248e1119090b3e00680352866023c2f4825189162782047cb1329e21db489884991c22278201ac463001a00d46268ad3088e1164239876b0ee244b435b91d9187620b478e8c550a9e314c0478bcb0a6e15dc27c8c4a811f116422384730ed644b48ec8095187500d60068035011e116418584631e3a17ec41682cf1a4a0944a7842cf88b20c2c62e82518ed644b428280f0846f1e1408140958bf62092047c4631e3a153c2fd882d16162c4458994f10ee21adc44d8825157900d6006808f006a0254691823719b5025622c80950a9e094462e94f11a4a00ec52e42518ed61dc489686b723b22f9c44d8cd4812b00c404a8cdd1a4a08de05487dc812b1164a78876b0ee244b435b91d917ce335429b81fd233e334a01ac65116162c4455e853703fa2784071845105ee02542a7803509220ff42199450812b025458980318d1e00c204ac1fd0a6e2274a78408f801a03140478415088e2c2c66a87a51a49023e167830b08b211cc3b5912d01e2027c17a8463011e040c228803506a1023e167830b08b211cc3b5912d01e2027c17a84630206114407582510bee17cc3fc82b12731021e3688451046e0254047836d0d5e021a167c0c508c62c4c20594f10ede1b6c35a82cf13c20764368808901b6141604f835187364952167c76f0d6a1b6c0628b130816118c4f086d10112036c04f81d904a31a34161938f0c0249520ecc5c70bee17cc30b87f90d5103163478250801b03140ec800d01f628cc0608a2905ba23244688a2e83b303140ec8351059e0304224882108ae20bc23991cd0b950b3e167835183b20304062800d01f60ee4a4787ef06a2156c2a785050a7a172e252850917dd141617f828126f2172c39b8755180211d21a8c2ff077a1414398913106a22a523f7c0fb291e0bfc3f7832a86a3080c03c8df3112d0766062800d03b20d4446d80c11042115c23987770d7203ec466482186b6342c28487370eaa11d42048d6086b70bfc10182810c9a1cdc299875508ea10246a6435183b20b3e00688db018a030416780fb152d0b3e101882f1a1e448c39b875508ea10246b341d9801a031417f80c1064603ec73e807110420b741de83510ab6157c2b2841106b6076416788870406506c3264887910e535c29ec53d14dd221e6518c8d08120f1a1a8c50b064602641f686a123ba0d442a784091aba172c6a5482181f6030446687ef94e614f639b840926850d6e20885a927de0d6c0e242cfa34e14f2062c0c5059e0034a1980fb1149)) (q (ReplayFast.packedGroup 6 0xbac2c480ff08ea1dbc35a87710d6e111c4f8830b054e29d4323852b0bbe2a72323c44d0ce2163c54e84f90c35191604d80208bbf13e48cf81df0aed1776a4f901e88731f2c896846127c24ba421c8b5e8b97115c239876b225a11849f08c0525d210e621c86748b5b111c4f5882f13b5164e56e94ef1885162623e800c86cb42841cd900b2216431c7f8883906c914a634887f91d1253ca26acd831b022cbc22c8238899b0b6c16e8c0e898b1024a52400794fe2a040038a7c88d321fc440400f8016003a21fc411103910ce19e84d4883b038ca28423b899a4ec2119c23b04650e7e21c839e868f10e41a340918d1e0242088c46702211056188858884df09bc8c7434586020d12082c3190209046e18c811a83c70c140f143f585fe0c0456b43cf85fe0c0456f41ad85fe0c0c1808ae280cf019c0d6430d85fa10fa11cc4490471094e224823d85ba187a11cc2dd018f102c30f404d962a53bc66f403585e2014c33640318a5e14e43b3400d806200d40268239001a20cc11e8253018e0c0422c84730eee1ae4a6b8e1112de30da15bc53328a5031e419845908e61ddc35c80c71905094e4198ae329d62b8211ec83313b6116423987770d72031c519423984a600ec129804d006a08e411e844718ca0cd420580d9185908f611c8253009a08f41808459006a00c423994830ede1ddc35a86b929ae0adc61a854b08161bb42c7861b0ae630ca15bc33504a508e612982f7009a08f4180803500623204634840b077a111c23a94ef05b60b643b78c4917aa30e436d86b50471094e0068102847b013401a8031001a2b5c57184470606115c23987770d72535c567833513b508e610c86ed0da2163c0448239047a1314129404d806a00c400683d118b24f7462688d315a60c3c2238de30e7e11cc269876b0eda44b489891d9009a315c186860b144a22cc61582e10cc2197c29782b6861b315c62a93c518563844512404d806a003401893dd189a111c239876f0d6a013212ec0510da10136625804d00762892026c40918a6315434f84f90c36163c6d88a24806b00c40068035009a09742248447061a51ec1dc82af1b050c36186803b088e105453d871d0bbe0e4616d8a12861b111c01d8a8084bb013417f80350062003412e830d08ae20bc239876b0eee1ae425288c529ae0e4424985f5079e0abc52243cf9166040a1c8c45708e61ddc35c94d70eda44c45a28aef158e20dca298f21024a0a5474f430d84ba0134018800d06190d6e54f8a07143e29645238f21024a0a5410c82ed21050c3617f830d08b211cc3b6877722621ae425288c506b6535c1c88cd10502332a1adcc2306b6309a1c8c7271b462f14a29852b03090c3617f8b4d165e172c5a3425d809a0bfc01a8031001a0c3422c84730ed61ddc89686b923b203c4a6b809f0722470c2e3882f0dee097401d8a4084bb520c2a7825c8723013417f800d006200d4186845908e61dac89687770d72535c46284a523b20e4401d8a4687230cd41a6ca07143e17bc52c430d861a115c41784730eee1ae425285df158d0c3601d89f0809b00d4018800d009a111c5858d29055e297215bc5390b26177212ed2a108d2193c2d482f10b6a0a2410c83cf264a4bcc12083d50e820b0c8df812d0c8a191c01985290cce0f82026c04d061a1cfc2e38035001a07d62458102809b003401893dd08e61dac8968035162e476467085f1091629a201ac031001a00d417f804d0892111c0fa82b728f609746bf42b7888e0bfc15b825d14fa0cd46a58caf08121d3a15bc44716562794205833501b22ba212ec54b0816124c4bd41f5888e11246c18d8115020ef419a82d91965013601a800d009a115c41784730ed61ddc35c81f505fe097430041f5806a0134018800d05fe115c23987770d72535c46284a50ede1ad436d876b0f9620bc0fa825d89260cba0facac716862abc577840b269604944f586f70c0a1bb410c8287058603161a6858f0112094a026c03505fe00c4006804d03b2116423987770d7203146d282811b4103162a58203018e368a026c00d006200d434f80c508b24d7c239876b225a476423987770d720bfc02687731035013617f84730eee1ae4a6b88c5094a193c2a588bf0406077c22893991b62103c6118bc5199615048b285ad050e181402690f283b32d2c46a8b4c818b2d2c4458b46806b00c400693dd006a111c6948d25081611d43b587cb1b9e348a01ac00d006200d49ee84730eda44c41c888a1278a0fd4043ce11020500d6043830b001a00c49ee84730ed644b4078809f0d3e00d439f85c7018a2294089c0e31129031617a88a501c6114437680eb02be0f049f14035806200349ee84730ede1ad44508d411a3a13e4205803514d1021e0068031162e20bc5884035926e1bb2018c035006211641808087018a20cc239876b0eee44b435c80f1013e1f04a6b8113018e311c3198c368227031c2918c46818b021c0188035022603142f481d909160ee20ecc30108b211cc3b5876d0eee44b489886b901e21f0425294d7118a027c0ec82dd28a6197c140852b0b1e302c5d586bb1959076667b86331961031601a8031010e044c18080c508920ee46bf83bd05b238446584113806a00c422380c508b2111c23983010865031601a803108b211cc3b5912d010e1f0423987770d721a848ed86f70406) (q (ReplayFast.packedGroup 6 0x4f9c5064131969a4e5c5664129968a4e5c56340b993de0ea46f989ea80b7102c5a540138026003402d80ff0202276a009c00d0026016c31080b9020228d205cc00d00b604a4080844708b211cc3b5912d017104a6223845908e61dac3e58b5f0b8e44b4974809f001a04cc02d891f020211645178a330f62288205ccf351445016e00680130c42111c02d80b9025220bc07f864c81730ff42238459061611cc3b5912d01e2027c05c8461248217c422c8409044102e622c847301721daa094c0ff023b1024591405b801a004c02d811d001a016c08080ff0b59047608086210251016e08e800d00261884080805b088e20bc0768384825303fc4f8411d801a004c09480ff0c42040408e4129802617c4223949d013e0b4a05cc3fd0879016e2238047a9de296201ec40b059d004e223800d007a03fc023801307fa0db41d283a708c6472404f839b07e5004e134800d062e00f423186890b8e47242a78129008e1a1423a87710d6e146407f8133088e0404153833f053a02e41cd801313ae118c8e4854f01fe08ec0ba91a702620d241f089ea80270e6c28c8013293a027c1cb836500b6008c93983b3076e0d24a778f85170e080467340b988ea1dbc35a87710d6e111c05c8593076218642bb853318fd09a60238129001a00f407f844702020474134949d013e118441d860f1eba0d42134c44707c60472023c00d088e00f48ed836d08ea1db4898812901fe04cc2688101023a1624185949d013e118402382690c62183c1cd9255153a171c3c4426987aa21ca023c09f06220cfc960809f09a20c4419f82b9008e0054005809d100e3f0a094c00d007a03fc223812907fa0db423191c923b60e941cd8636825300341348463007a47242a7831702020e2423a876d226204cc07f82a7067e0a442c480ff08c647242a78101073608ec13784af025221ac0e584bf0692278a137c44704de04a443581cb097e0d24a778a4a854f11d43b6913105ca0b9c153858884d300f41c4800d020203fc1d3811d06ba0a44223813308ea1db48988589293a027c01e800d0882171c7ae946f0c1e53bc134444188c219b41a8917f0c1d0d76006803d020203fc08e844707121104a4e809f074e11d43b58461109e19b421c8f5d0c1e217427791950016121c1ae851108d30d2453a4441888e0f8ea778a22871311d43b691310ed60034099831123b64e442cb828b09a20ae41738589090a03fc08e8ec7217a43c42c28890823b16b44f8403d8266003434b803d07fa0e2428c9485023a203c432411d874e118c2fd811d10cd0e2601e813307110e962058409163e11e4674438987fa00341c486970cfe118c1fe83a702390e261d38697062e219c3dc8697062e0cf4286403d801a040400680ff007902e63b5912d017104d62758e8e807b04cc34b81350cfe153c01e83a708ea1db48988463088e00341cd835108d20e241d285890cda12bc19e88788713027c34b84630a32111c1c4866d10ca275a1c4c4750ede1b6c3b5912d088e210c88480b8826b04cc34b800d007a219c407851908ea1db48988447026a0e2414e8fbe8713280c4308aa529de2dca09ac3e302661a5c01e800d10ce203c19e831708c61a347fe885f07da0e84049805b07120e2c13380210b86026c09a43e382661a5c006803d10ce203c28c84750ed644b443280b8876313f427d8c5e807b003407f803c87530b844ee42a7895e09be223830b054e11d43b886b729de1bdc44d86751422177c5f84185830a210441e403d801a0e9c099869708c6004c22384cb10be1774220854f0cfe19b4257885f074e21bc1cb867f062e118c19d833d0a1a20ac137805500460f8c1d983b1076e0ea40e286e9025200f2257c4750ee21adc4f5889b13b111060068133095e1a5c1d384cb10be004c19e84408b0b44c49cb81fd152d110618b84630d1a17dc43383a10712099c35384410252072a220c3170d1a0cec1d0885108820e241c580150c0d12be2ee8697074e132c42f831708c6004c17282910b0a191c23188670d1a0e842f985f7071200cc2e18df10d4e12bc27a84750ee21adc35789eb0d7615dc2bf81df20091aee299853715951abe23a87710d6e111c18594ef054e1bdc33a857703be15fa33ac5330a6e2fca2eec697074e132c42f84750eda44c418b84630026162417282910b0a1774323c39710de09bc02a802329891776231844710ce1a341d0838904ce170c35384af144653bc2e5d4ab156d132e23a876d22621a5c23184cb0b0a16247fe867f0239162622388568b0b0c5c148850c8997118c43e85dd0736219a1f0c89b157d0e9618b85fb10ce132c14293250aca3a3a1c9c36b087104ce006945d02650e1622385ad29de1bda099c589088e0034099836d81fe42741fe845708e61dac21e8877105e19321b5c64f083a0e2c1b6825c8267003408084470c8e003407f836b13d6115c238876b087210f4226864f02650dae07f82eb009216b203fc2410a56017c0e14049888e20bc22b84710ed644b432583d101c230142e592e90dea0dac1b68049074a0e141c9807f25c10e96011815e8727113422384710eda1d4c1c2838925c200e42c28671074a14ac36b92ab072504ce1b6802307c1013e3fc81cd0396069c02781330065191e00681010b1228d43238a988cdb0c2c438426984d20a2c52c4647801a) (ReplayFast.packedGroup 6 0x41c0d78128820f038c563810706c90a763b6913100920b2c009800d06920a72169d4110da10abea018ab8853b0db4094408f8ee21adc3b6913100920b2c0718013001a2c4404785f1053a2c543ba8abd0a6e4ce455482070afe13f4584429da72e37cc55e82e1020e2b9a047c00d00260b2c0248349011d05de35186bc811f111c047404988b231740bb84590596111c006876b0eda1ddc89691310d7247642078049055e0c0415b834f29ae0a7422c876b225a476417982d322ae068c41a8543192214848a881f108c249f41b042af80920b2c0bb84590ed644b48ec8013088e0034157855b0ea2338440c8c04855f0124165817700260abc169c25f09150abe22c876b225a47642078cdf0f6222cc6424049859605dc22c876b225a476420787770d721db48988013088e0abc18082b7069e535c024829d97e60cd45eb421b8a5615d449b878480931db489884590ed644b48ec840f088e0adc3bb86b9001a0bcc0d18605053a1144024821b22ca1bb2024c00d0602535c22c912d23b2323c20593890092324a14ec30129ae0a7428b915117190abe165817708b21dac89691d9081e1dbc35a8013001a0abc2ad82f708b244b48ec8cdd0816012467092850b8e449427c8cd2855f11643b5912d23b2004c0bb8cdd08160b2c207800d05e60abc9c4804919c10abe22c844705a505de0b882af06020b2c006876b0eee44b435c847729ae027c1b683390be205dc15c835117c2145c5a84351a3f253b41028b7c8673003400982cb055e0d2422c83010ed60db43b69131088e1a848ed833906a10abe16582af00261d2c1ae4385837a01b4004435d801a0d26071851b0eea205201ac451273203a401a42af8596004c0068349055e4f446a2845901c61f9c1b6835d17fe0bbc14492c927a6141c728436d8632038c17981a30fc210d21b2c2f30346300c3029157106a4d942a1852128190abe1a482af05950d763f38bfd0f622f621a4c2cb0026003435091db02e21dac3b6913106920ce4006435186a2031c11c82db184d0d466d2939718490b4e70882d286930c640718d450bc64e5c5ff81a30467214c119860486730c6422787cb28160be415d81a902b6014407542d38ed61db4896913123b2337c66e873b19090b2e009810285730a2497f42a7941a4e5c52b426998ba4f449ee42458642118c9e486890be6159c0d182f50ff20732114ca0f13f2081c531421b857a086c97e41b1962a1df455e40138202004a010c20729f1004e0108013001a09a4310822906260914164945d08b231743b5912d0362476452b4269a8ba27ba114d45d153d0086009800d004227ac4f689ef01f24bbc4f840f98816111c22b841908da277c3b587710f961adc3ba89d90a6e0b3c4eb814f05161c4c0f880f923f9010e2238b0508322d22010c013001a111c114826900420ae4165840b08fa011a010c459054e535450f8a99153a14dc62e840b0ee21dbc35b86db0d6a0b3c503814f05161c4c16481a9035647f402192210bfa291c06180bb0041010e1e882c923fa48842e3809f07de0fb430c80db01ba438c84a90b109f2023402142cf840e1d72153ca9f143a2a6c54b91db10ce057c205854f0922081c2558a0484d31164223800d04d20ae4165840b008e11c43da82a68597111c4028a548573295c19c8a9a84d31dd49c48a9e84531164009800d062609140b882bb03461dac89691d9057208a452a82690ded08a63e582f9263205740d5833d04510ae63398a57143a121454b86972682057c5028207219d008634d8020854f0c4c23186910fd61a242b385c70be614a214ecccd06723242134c40b009105c622c8c5c81cf2b949a58af08027004c006862101ce27c44f584572202329c1d484ff13b1039e310845904d2039c89691d904de0a3498c8a9902e2287a137c6f702e22832134c4590c420c4c0d184ff048a2a643d88a46848b1164a0580e683630a3476340e7888e4672009c00d01ce06c42059389048a27ac00989d8848b102c3288313088e14c4a77876d22624e5c9e28a19141a282c29991db10ce086414282e500be49420d8d389152a27b40d88a1a81cf195c34b800d088e039c20584750ed61db48988245272e09a44ec4245a2624f1412289f113ba4f9c26889de81cf039c54e8457152a05c450d40e78cae039a134c40b088e14c4a77876b0eda44c49cb93c5143e28345058285263109160d18313281613fc523415f8a6e4d52033c44d02be21ec033423ba8ba0ee2110c44507720b2c540401387fe01e2006c013001a08840808a288443004c1108245088a003413487ed047509a60ba800c848b088400680ff08c2004c1348b2f048a1694596424584d2004c00680ff04422cbc009800d01fe1884595840b16522c6427c94f10eda1dbc89886db0d6a4f1403c8ae9158209bc06d80dd0c360224030858f15560a44122426f81fe18845958461013e18642e38351091109a600682690c420884009817484d3004c26294ef04d208840068461002609bc67c85a519ed09be0068013044205d4a6a810114fd09a622c84710eda5274009800d04d209bc0808a4c84df44c49e2809f0442004c00681750bf6247c0808a3a84d30034009810114f90886009800d04d2251c3ea875508ea10241104269820229ea11dc101077108860808a6a82eb040454041339436)))) (q (q (ReplayFast.packedGroup 6 0x3ec05f8007007a004c006811d061a0ce4205835d07220b6c16c833517b50e461b083bc86bb4e24368869f0dda12041e090e686732cac6bd8cf506ba0ce422c82d903461f7c657820b22a22eb21c4c3930e5d0ce660682db06b90c3600980bf023a00f4006830d11120ce21b0c2fd06022bea1aecb2b19ea11641a8c3011c310c3622b830306a2112416e8239061a386467a43519afe33dc1068b2c823b001c01e800d0692047213dc2db077a152c18082091651047605f8007002609ec2668013007a02fc35091db023a0ce213dc00d0267038c0ec8005228e0d9208ec30308ae04cc1de84a9165502fe003803d00260474009803d017e001c22c874b19aa1414371871f1166325440c867c817f001c07d803d002602fc6928b0b08b20d4413d94f086a300f40098d25017e2fdc69183511a4e0d7400340bf800e00f400980bf023b03ec58540bf800e0bcc01e80131a4a102c22c80bf19aa02a418394ef088a4a9c1e140bf86da0032038d43329de3352003c007001a004c1b0811d063e03048d5809f017e29ec1c48391142601c43989131072e01e4540882714fd0e5e009800d023a03041b0831f2356027c05f838914f6284c10480070bea0b2c53f4389949a068c0f6921d028245443608a3a8107193c18c81a305ea125c041809c86c3004c01e8a5c800f004c01e811d0182001c52e839100e21cdc3aa84c508e901c6792822517d1001e006811d00e20034009803d000e22245404225865608941974007877204740608013007a19cc0038d250832335213dc76b0eee44b435c850523b209ec1a78cf2867334a4597830109a9088616d93bc823b040c01ec0ff002600f408e81010c422a0208ec101002627940068013007a047411d845708e61dac89691d91499047611d8457051a4c648ce403d8202003408e801304422ca459791810d22127c596803d15810886009811d001a0ce42058013044253bc0068a4d0a362a0219ccd811656460424f845906710d46298916f00f10ce66c08d7b22ee329c606411d8202003400989e5023a29f41068a4c823b4d0453e840b08ea1dac3b887cb2632047437f82f9050a050453d8a3b142627ec10383da861b2cac20c8afa84f72b048ec8be884af04640dd413388e611d4224886c823b16dc4f24071863e03040d1807105ea462491b4013823a00349e88133023a004c006850b013e03ec0609389250a171c9ea814104f60b6ca18825714a909ee50d840b08ea1dac38d825b1419095e2a583bd044b08241864133823a004c006850b013e03ec07f80c102664a142e393d50282299420584750ed61c6c12d8a48826700349e8811c825704ac0cb411d801a004c0998257023a03ec18f91ab0182089413d82cb8c9e119407283a7082211342d9844307d60f14a5f84bf287909ee223827b14b22a643db8a9e84f722445fa9009184d089618f91ab013e03ec060844708ae0c0ca4184730a9e1dac3bb871b0d72089437b94ed1419089678c822484af0c7c8d580bf0182111c0d1918503da48742a79151001e520c12b400f8182039400742578182068c18f91ab017e48748c280fb01fe1a742b18071024e072c2a184b5233212fc2344133802603ec07f8a69001a004c08e813301f603fc060844708ae11cc3b5876f0e361b6c524846f0612153c0e38a6714b6102418f91ab013e03ec07f81f112ba0504164825501ba036c10a8061011228e44fc82950d7d071e3f38a0e82670c7c07d80ff230a153c0608447026629a208ec01301f603fc0608257023a0034009831f018203fc8d580bf034646140f6921d09d6454414d827a801f0bd430881c7001e01c213dc071024e072c365819684af111c44c42258606095415293bc826711bc524411d888e04cc16d8225023a2a72112c2db088e115ca744133943e286c2058132823b0ef417e8a58807b01e43e38755007a11d2073d1c1266a07c2047c3ad114d016e0a793cf0e7209ea024c33d2631010e18c920680270b2c00680490026010c02d847527a200f202dc44700b6122c2e384752386047202dc44700b5010e009808f00920b2c006804327a2039a0a8c2f322ae09a42a140e78eee1ae41a294d70eda44c43b587cb01ce095c15783390a2e53b45508acd08ae19ec2a781512502089219cc40f11ae2b1a157caef29da2ae212bc7770d721db4898813108ae041a073c44705e6455c0ec852b28a600ec5a28af30a2e049455940438eee1ae43b691310ed61c6c3e58013011e0124165800d00864e2412892850b8e0a749ea8f2502820a9412b4043868a535c073833500850a762078209157509a617981a3106907660d1860480870d14223860103b20adc0214107820e14249088f24820f2aec3f38b0481cf039c57a4013802600340838269020e023c009804915ee0b2c006876b0f964f4458b93dd0612206433c4107811e004c024800d1626102c23a8af716261dac3e5934b162e1dbc35a8b11250a171c4548b08811f0b2c3a5808f0092111c006851b00b711d4239845700b5023e0248447001a1db43bb91310d72023c08382b70a2e0a742f883390eea20b43ad8aa1159a041415743398be24ce4559429d811e041c3b69131088e0adc02482cb002600341a4836d169222d45654107811e1ddc35c876d22620124165800d053a041c3ba882d158e0b6c9de8b46820f) (q (ReplayFast.packedGroup 6 0x2f3a1d8c457074a0c0c50a94ed15090eb65e794ed18d9020e22384a5105e304a03dca150a762a2200fc031008e001c03d8083003d046e0929488803f046c223840309e6176c46c87770d720c0c800854f007a007c1d685170762068c4ae9151154d0ec6622839716c50eb658093b71885007e223840309e6176c46c87770d721dac3e58325118a251c5c5801f072f0a542da883c8237384422b8447150a3174a41882f0ed6153c515912d276e1f5c4f3408380f6193c0188047088e001c08d8403007a13cc46c85cd0ed61ddc3e586b90106038c8a380fb088e0e441cb8947106e17bc56f4397968617bc5574391918a145c56e4083888e046c20188d90eee1ae43b587cb0432193c176832507220e5c4a3801f0b6a17bc14482d325e6020c4fa4397864a007c2f78a008723231428b8497145d046e708811a84df231428b8c6c82370ea43278447075a102c08d826f072250142f78c6e8237115c08d83970fa90eb6327830311b240043b5854f0f96046c1378391281a28aa1c8c49716d109be28b8a848237251c542407b8062011c003811b0606115c223807b080600f427988d92002176c3bb854f0d7209bc2078385105e2c149db8c46870b0b7488088ce823700c4023800700f638441c28447080623643bb86b9060640042a7803d0722100c46c87770d721dac3e584f30b9a171c01e821905da251c4628b451b3e2f0c072831b051216e475a854302350e16201838480f701ec1d4c457074b1cdc1cbc75518b909be223840311b21ddc35c83032002153c01e826f118a0e42137c447080613cc2ed85cd0606115c11e8d0d171a0a541374385888e0e121c8c30306560b7451993b713dd0e1618194e480f73844181832b05ba2a22018c047000e00c403d8385088e100c46c87770d7200f41818391055e03ec19c82db14150ce622383388723111c20184f30bb600f41c880fb15de2b944178775159d0e46223840309e617342ed83032002153c46c87770d720e442e38a37148220bc28b8a21267227da1c8c303088e331c647882f29da145c61a8be3281a2dfa1c2c07b0606115c2238cb7105e3174a418c2f0ed61ddc2a7912d0d7253b45ee8775034632244ae91d915d501ee22b84470e0a500a018c047088e001c018840311b21ddc35c940309e6175c2e985cd007a0e1403d80fb15e501ee22388d90eda44c416e807b0cbe14bc29c859f0f421a9407d883e870b111c20188d90eee1ae4a018a45088e100c46c87770d72500c3b6913109e6175c2e985cd05ba01ec32f852f0a721fcc3f1435d85b2081408c92fb056608aa018c30308ae111c8e184732906134c3b6877722621ae4a0188ff19760b7411c85090cc200c432f43398606538a17dc2871d090be600d8c5685a716d4246426f8b7620f20e5c5db0ebd04ee37785b50275046e0e681cb05920694093819104f9011e02380fb000e011c08d810127ca34cc20184471a8211b43b786db162e22f415191011a8a08a622882f7254e06c620193b48237011c003811b036203ec22b8447038e100c01e846d15ee3e043b541c7961a201466b41b18236011c00380fb08ae111c0e38229080600f4236876b0eda1dc43e587030e2e1adc4a38ad306da2af40d8853708a20bdc13782c515520ae457382190b6a52fc144813a858b053c405933885730b7c103811903760acc169426f86da2af434f8b131b624e6416784bd1552151c0d58712837b081c0de422988ae111c5868939061e301462e882f0b02378c2e3876b0eda1dc4627854f225a1c0c35b85b725d22fe404f80a10a6e456c5c98207059e34bc15c8385192d071e588803d1a59046e080804681f34e5c6384049a72e304a023c049008e29a202dc2890b6a16e4979808103224c92023c447000e03fca658a8b080611c43b886b7153227c445e800d008e0bec1518a3522022a7c17593fd0eea2a7450f8537059e281c9c8828b029e016c38981f1252e06ac96284870a8e4b4205fc20109f642c490790b28093111c00384570092040c52f840308e21dac3e588eb1492111c22b840308e21dc435b876b0f96039418d8a63105e289405f8a0f038e14dc533864f01f2299411482f1043237e4144811b24b206a434d82c4845311c43b687031472298c137895d0e26153c114849084df066412b828f2672053c334819484af283c16f89f90452095a07cc769059e153c4fc814f03e102fe223882f144a115c8c287750a9e299c6f182a32201012622b844701fe012420184710ed61f2c05f844708ae100c238876d226200f44f5882f13b609bc4ec87e713de03e49fe89ec84df13fc3ba826f13dd012607f8457088e2a144f38c5d105e30143b5876d1456171c89687cb22620c4c3c192e923b20be4a058a150eca027c527814f05762a2448f804913fa38fc51e40cba46a032a137c3a91be505462238805149d04ce07d8b0c823b09bc52b40bf807a23ac4ef403d861e22f2009ca31150e27b4006c30b1179001e01e800d27a2004c00380bf01f604cc01e874b00760544266811d0672115c22494e6867305445978cf9061b116470c415186060c045974133801a001c07d803d02661d44728856102a104ce0068007007a02fc009803b03460bcc0e6852b02660d846ef8cf7165a04746be845905b21f7c658820b22a22eba08eccf7165a4af46c1403d800e) (ReplayFast.packedGroup 6 0x1154201847114921dbc35a876b0e3603e42358e7d06460a6c02d8c9b193a30ac2e88031224a3d545ba405b815e016c2e88a6480b744ec1828a24808f016c0808013088e001c00f80470806092c34880ff019208e44ef80af20aa5174209424b800e011c11e80ff0173111c201845508e21db489880b8847b111c11cc403001a0f8a023c101008d043e23385a4808f054407f89e68027007c32880470432004c27f91470e8a038c0814013808e38440098047000e043c52f41c59bf2055c0d280c4817f086418e8287017d031610c85c1018a091a087c01f038a170408792d8838b0bb432882391bf2055c0d28219018a08fc123900d0b5e170c0e24239888e03e2062c09b0189055e32882ed1bf2069409780c58322142a05fcdcb00a617e40ab91b08027040402380c5088e100c22a84710eda44c41428219003e001c04184d10f1e03fc11089db002627ac4f78533017e196c75189d68443111c22a88bd001a0a8c099ca33220228ba062c047050a007c00380830202134407f813318ba11640624133888e001c5158a87081604cca4e89e68267001c543840b003e0c7404f93250b8e28ac3b786b50432111c0098a850c2e02fc2c78dcb13f9011e023805ba712007a023c01f000e011c080805b05e604cc07d8447036218e40bb41b195ce00346154177888e115420184710eda44c40bb800d18ae1ec462941779622500458a413381f6111c22a840308e21dbc35a86db02661b4404481b1162605dc10dc10f0f0904ce22a840308e21db48988499001a30ac17c8c5480b70c746278c9700b604cc18e8459022234c4098c7b11a59016e0998ebd1a5e111c22c935d08e21db43b8876f22621adc35a8467278a34c469682ab0826344c27c85df0436430a023c01f000e011c02d844708aa100c238876d2262011c07f813126e206b651c8a632802299a098c0470806111c22a84710eda44c407f88ab088e115420184710ede1ad4532813102ef163c2de85ab0c2e171c0bd406382ee018a098c2f5089a19c4087c5410a7e06dc96d817c80b703fc52f4047888e011c07c808300b503e64f0800d1449016e02d844708aa100c238876d13da0b9c89889db017227ac348878f2722275c10084fb218e4c6c864405b888e004c2238455080611c43b7800d0d6a1db4898831d00b61622023c04718ba114c22c8b0d268a0316a788b3481070b9c04140478eda1dbc89886b514be0b9c02380838d264fe2023c31d150e102c023805b8d22119c0878689090e120c2e38528808f2a24223879080631dbc35a87710d6e13ec2be8ef72249007e018801f008e001c0418e1100b603ec1a2405b888e016c22a8403117a187c16c80f880b7016c65e40838062007c0238447000e03140d6808308aa100c238876b0eda1ddc89691310d72532407d8acd02620864197820505f62ad2041c4471832020c16d80fb0f3e031c3878d92835b001c023801f0062031422381ad08aa100c238876b0eee44b435c94c901f62b341978209168d06b665e805b01f61e7a02dc08300b5031622380c508aa100c238876b0eee44b435c94c9035a3a4c07d836d15c6231455a41ad86da03142238455080611c43b5912d29921ddc35c80f929ae03ec0d640f981f62bd2062c083018a016c7088cbc818b0db43e6408381f6532a02dc3a529ad00c60038047003e111c0188a8b08aa100c23887770d72287c1978209153100c622380311516115420184710ed61ddc896871b0d72532402d89f1146a29640d1831f05fa02bc0f68f2502824eba02dc455080611c43bb86b914b222ec8914031888e00c410c8a8b08aa100c238876b225a532402d80830c9e27c43a28a348107111c22a840308e21dac89694c900b61db4898821913e228d454f874505ba1984295884480b711c43bb86b90ede1ad436d821905da092c0d788c500b6193c4f88a07069a0c6c6fc8125050e372c0628a9c80b711c43bb86b9118a0bfc3b69131044606bc54f835b04722a7201ac2190636039430881a505da3ad402d4031951600c42238455080611c451a87770d7250145038517153100c622382ff1516115420184710eee1ae4a6b8a46803f011c2238083080623643bb86b9060613cc2ed801f006203e401a822129da103a110c447080613cc2ed803d01f62aea01ac0470106111c20188d90eee1ae411080310432011c00f808301f20bbc0718447080623643bb86b909e6171c01e8303064a0ce411e845107520c640829259076600d21d4c0fb156d08f619582dd04790ce622388d90ed61f2c4a380fb158d08f607d8aca81f3111c20188d90eee1ae427985db01f2088450640f9888e100c46c87770d7213cc2e3830301f21294a7691f9145e08140828a0081f30864223840309e6171c01e833901f2193c178823d0b6a0a2497989d914120eec2618df88673111c20188d90ed61f2c4a38a18847b111c20184f30b9a286a07cc403291e0ce2041c01f008e115c223800701060ec4382822108ae2fac62e876b01f644b48ec8ac28107011c00383b1075200c40238303000e020c205823d29da1d82041c21905de0c0c04183ad0632038c92c8325088e13cc07c85c708a200d408283b38d3e16d414492f6847b1c3c60a40f9888e23643b6913109e6171c18180f9020a08f48fc9397040a2eda11ec30308ae08f460b40f981f2))) (q (ReplayFast.packedGroup 6 0x186c2e3858f1c2a4b6c2b2804e817f145c17f820329ae152c8918a551486013450140b9815a111c201845508e21dac89694c913d603941919389145e100c22a84710eee1ae43b5871b05fe2314a6b80b9054a2a545208a012402013437b40b985fe535c46280c71e4a2f04663804d1a1102b619280ad02220c8c08140ada7122a1451582030a962a1a052ca3113ea01340398a22809b0bd4026407385fa198c792405b864603943288150809b086475a80be808b004c00f8007008a2a240269389146501362238455080611c43bb86b90e4e2a5a022c01f0026111c16e807308aa100c88084710ed61db43bb912d22621ae4a6494610a12163c052805b008a27ac9c4804d1885016e16e83250d42460402d8132814b111c22a840308e21ddc35c82dd22024e2451782ff29ae2902039c007003e004c9c48a2b088e016c398873722621d5415b84750812354202dc2ff2921013607287a90512055c73440478eee1ae452b88111489011623882ff0d5100c62f6856b0b164a12009c013003e001c023804d00b601cc07d844708aa100c23887710d6e0294178803114c602e452480450c722992022c0af0a6e111c22a840308e21dbc35a86db0ee21adc3b587590e360b3c2e880ad04b6449406e83df008a13746e184f907f102e629b82f106460394328821926e237e453282cf13f20a1c28580ad144a06a492c8105032217e434d40ad8a6e07f48cf8a5a80630294178844708aa100c238876f0db61db43a9876b0eb218e42e0844d25b229942958031149202bca0b85d101120f7421183a3079900c65fe92d90b820bc423583230ca208646fc85250a8e130412080c5050e06a45a980311795029622380b880e703ec52f405b808e3844081804d81fe007c0238013009a44d4080801f000e121418b805b00db1a4c3fd405b888e100c22a84710eda44c43b5912d00a602ac6fb805b01921bdc33a841320a5016e11084470806115423887710d6e1db489880a700b64e5c54d8a9702be0b3c502405b888e22f415184551432440450e404d808e004c00f9135000e040402d4047808e03ec00980470202007c223807308aa100c238876b0eda1dc43b7871b0e061adc36d804d010a043c5888b13157a2b9c425853705be0b3c554806315a64a1405385c715ee4f540578e3a80c714dc0df81fd00d601b48cf86d10112036c06f80ad014a018a087c447008e01cc22a840308e20134065c76f0db608a2042c2f70c710136223807308aa100c238876d2262004c0238101003e0214702804d0a7a4e5ca778abc810b111c0bb81b080e7004c0238101003e001c49c8c97161a2fe422c80cb1a620214696831d0a6e31743b687710e061c5c35b82b91726119c0538c4f1136153c753868f1d7a01cc69740a7829e4f52039c45918ba1dbc35a87710d6e1db4381853705be111ca4e935d037e226c05080a700e601b42a785530aae1ac43468591289d032e22c8130808f004c00f8447000e011c07f80cb14be115420184710ed61dc43b787590d6e1b6c35a8a39141e298c29b850b013e043c8c092850d1e171c53283df224a0b3c27c80db01ba133c04691fa821f027c3b68a0f14c614dc51c82df0ee21adc3818a25033607f444d83c904ae15fc0dd854f09ea045c9128e14808f011c08140cb888e297c05cc455080611c43b691311159011e009801f021e111c003801f0196100c22a84710ee21adc3b69131017222f400694ef054604cc99593d5008e440408e8a9b143a29140a7815f059e2182065c10f00b7279c22c8c5d0eda44c43b28a8880a727649cb89ee808f44c454b8a41278a2a52009c0471c22004c023805b003e001c08180530a160c8c072865102e6068c06541739cfa05cc0928295031905ce73e844714be115420184710ede1b6c11c89f901ba06b47df8629216205cc84a41ad835a1c443168838835b18fc31e8faf213d014e00f810306460394328800700a605460d180cb0a15014e0038ebd003e040c235832305da111c73e81ad043a1154238876f0db60544092823901b602243d98f6f047a21d402981c726b508f6191846b1ede38548ee837d2522388c1ce82468473027c2854151888e1154238876f0d6a1b6c3b5871b053e08e4057815116ca2e5c1829417062a4804044858f1bd5054606d808902a108e666d8c3b19ba00c45c2421d9d7a11ac19182ed189e34b469794f100621dbc5c986db024a142c04f80db01121ecc2e092d91ede071e10e8246835b040c00f8e7d000e3af422386a10e2247749488e2309ce00cc2a185870a16027c52f845508e21dbc36d81ad024a450c9ad41ad853e22144fc405b8202016a0a8cfbf1ede223202dc0ff003e4e2400380c9088e016c201845508e21dbc36d801f062e0bb411e89df015e0544821833f052203747a989d702e640d20a8c05b088e100c22a8471047a277c057800701921dbc36d833d035a03240a889d6835b411c9078de882a3037481b904702fe483c824405b81fe001c0a889e6808f004c00f8007008e016c0d680fb2712111c22a840308e21dbc36d81b102ee1b440448e771876003457b41ad80b603ec042c447038d016e2238a5f00b6115420181a3064211c43b69131149253bc4f080e50a1607b40d68055010a184202dc44714be115420184710eda44c40d6805b01f31a3ca31405b888e) (q (ReplayFast.packedGroup 6 0x374009810715d202ac48c922d1d9644b42e385590e5e30b41a785170eea4ce45ab410785ee115c00986d328060b6439787310e3a472c3e587030e2e2b5c29594bd0eea171c560933905722aaa06ecb290da632b203dc403161602e448c405381b2004c01880c501f6014c708807a81b3004c01880c5007a001c6b58d1f01ba036206fc0fb16490376009800701ba384465440dd85ee115c009800728060b6439787310e3a1f2c381871718c21dd460382c523962e9c29582b881b3001c01880131a3e35ac062803d1ada03ec59282e918c21dd413d8c06818b02b40628031007a193c00980dd01ca0c6c05f84030026297406c8a3a81bb100c22b80dd05a602244f280ab061e0f0a06ec9e514ba1b4c51d40c5806200f4009869f0ee6297453e860d147502fe17882191bf20a2496c85c10a4a09040e1919a808b11342e092f6806303fc0808013015a00c411d8044807b00f446d803d01f6001c009803d017a013c3b68403018a29fc8988a7b017e2972062c0ff007902f607d8a76807b004c003803d089251ec6b78919080602e6896897a807b004c05c80bd080600f40278b29165a1db48988101161602fe18185f528a615c480040bd8026115c0038d6f164a35ac18780bd1a3e0b741d585f526f23864630820b180e33bca028ba6817b040405cc3b9002600c4056c013000e29da052c3070ba21eea03dc07b16561834574407ba3761b4c6574053961646ec692404d91d602bc0e540498202347a00dca7f003628ea022ca7d23762792018ca81007a279200fc0af0ba244ea009c447000e007c00980450062013402987310e6e44c43aa804f009203ec39b8755010a111c0278171166d014e02280fb000e007c009804500620134223805308aa013c3b5876d225a44c4a64807b240a1a3c05691811d6210a203dc325088e04a415b81071c0a01ea029c0a50cae1a3c8c08052814b0c940528509017202f4702838508b22bf205ec7d9075902e62528281182502b6a6b82ae814b363c60b834f166d012615b804880f72b2c25285ca80a71f64a6b8053240a2f742528c2e80a7305c2528c70809b011407d8031008a004c00f80070ffe01ec2238455080611c43b5912d29921ddc35c876d22624e24026805280f71ffc223938900f61cc439b91310eaa05c4056407b84de1f64a6b80a500f6317422c8b3705022b6203dcd8f0a1201ea052c4470eda44c405280ad96660adc59b40a58eda44c43b5912d088e1f0423b807b013e0adc65d863319fd014e56e82b715c101362238455080611c43b5912d29921db489882ff118a535c0268385160a22bc5a2404d809a0adc5778e93155d013e22a849a809b2acc7498af28063011407d80450026007c223800700a600c40268455080611c43b58777225a1c6c35c94c9009e01cc197829d014a02b405380b90412145c55040b9958e081455740a5894a080c563404f95922d0c25282090a2e2b7c12880a715610136223804d0816029422c830129de11c430f804f0eee0b6c35c8beb1826029c28b8b58814b2ccc45a8ac2809f11c430f877705b61ae45e78727182501362238c15166a363416d82091a2100c617b80e30ca2111c0278455080611c43b5876d0eee44b438d87170d7253240268073065e0294018839115a22a8c74986d1159e0224a6b82ad28ae163c10d404d8ca22d0c026803183460c84018404d8a2e2ac41e78adf102e080c128831d0099013e22393890fb2013c05c8b3311162b6205cc40b08b253bc23880c70eee0b6435c826f065e01ec1018c3f185e3a4c5b4407b8dee32dc7498bb2809f111c59a8d8d18de116462e82030e5a1ddc3ef82d90d7233f4137804e80a70114009801f00f6111c201845508e21dac89694c90eda44c419286a1230218d4029407b80260c9400f800701721a848c087d9017a01ec60a40b9a7121f6405c80bd8a960ef416e8c710406363a05ccd91166a0b7422c91011b1902de1438fde815b2b741048ab6814b115420184710ed644b4a6487770d721c6c17f88c50406031ca6b8aaf054a2bbc9008e930ded01ee6c8853b18dd014e7088858809f2ed47498cb8808b004c00f8447000e011402780530d1e4604758807b05b6029422a840308e21ddc35c84a51e4a288a052c2db088e293c5428a2b1e4a082439a8d110d6e279c6fe889a80f7285450c8a09141a11542018203066e11c2029c0450026007c223800708ce01ec0528455080611c43b58777225a1d6435c94c9094a02b445b88dd250a15ac04f85c707be0d7c1d093d508261eac02940ad865e08244f540a5950e22d4542407b888e285450d84010ed61ddc896871b0d72532419789d91432080c28b88b713e62374942856b014e027c2e381f11c762832029c1590855013e0228013003e111c003948f014a01ec22a840308e21dac3b68777225a44c435c94c900a63c9415385eb1c2a15ac02782ff094a473c1018a1880f7523c192807b1456285454493970f921ae47928e05149d02960228013291e0c9400f8447000e029422a840308e21db43bb91310d723c9415380ad1c0a013a056c2ff094a031c50d40a5864a01ec4418a2a809f529c50440458026007c003804501f2111c056840308aa11c43bb86b90ede1ad43b5871b05ea02e428b88c101ca0c8c9c480bf14620294458850b017a02dc51384f9224a) (ReplayFast.packedGroup 6 0x306a006c301001a31d45e88c770a6e0824a7687350d6e467c62d400d860200346ca8c1d094a1cbc39a912d0d6e1e5c6c388670a9e226a006c00d064a03b408e88670abe02f411b411d8da63614608853702390036295805f05b20c04327832b0e661b6c08e91db10ce199c332855f0a8e12fc939800d22f61f941a3411d86020b6419587350d6e1b4c6c28203233e353a08dcb3d0c1a2cc2088c62f0655043e1819466815f0c0c56d8ac50406156416d819b049a1cbc057410797da310472e8c8a81bf31d460d8cbf009a340206eca8f01b3467c53640cd8ab2080c86a40c7945a2a34062cf110e3a117c4f440918d1e024205cc31d283d02bea76832904062f42056c2f5089a02f42d840a588ce0c7417a868d036e11343388f670179024619085e7084e4f2434485610121028e1018a2c812f082c1018b6a811f06949c7407b883e391a03cc3870aa614b40d0851e80633dbc018851280e73dbc018851080b7156402d407189f215da036c0c92085016e3e9870b0fa21c7c2e740538632053c1478081281d013e3b1934c809b0bfc10a80a309490126249872e808f4534118403d8582023a018c2f50a8212dc338401b88be1c72009cfcf094e13c2006c65110ce17ec2e44007801a3844006801b05e200c431c8049015a011c01e800d0062004c0038a7d14ba01340278a13041229ea027c05b14f6080c514404d8ba202bc20184552246014c39784172279011e081803d8036041c006401b801a006c0098007007a011c17780fb009a1154201807106c2013c1298b2d29de1e0422292a6809f33dc0d98afa809b35bc6778d1f164a025c16e830c808f011c1dc803d0026012453f804f0eee1ae4009850914b9011e01e801b0026001c6b78d1f018a0f1c677403d807a0034018831700d900f600d8013000e00f4026807300f203ec0578403008e105c224947b014a35fa03cccf7089203ec02340739ade33bc6b68449081653bc06f404d820200f60098007007a29dc02483b9009e1ddc35c876b0e3629f40398a5c8093004c00d8a4c808f013c3b5912d0806115406c807b00e20b741b080c6807b03fc1dc80070026006c0268cef1ada102ca77803c801b006c0188013000e011c00680fb00921a3c07f87110b8e29dc51d8a4d14ba02bc40893f322a901260238031001a03ec235801b0026001c0878a771476293410a8a5d05fa204439780b914f900360238031001a0bdc08086390026006c00380490806037403c8c8715d232bc052841729dd01e603c83610da6535c57d8b2b0e5e085405cc71b240101e65858cd50b463492024ccef164a32a468f80a908b20b642ff4047809203ec1dc80490036004c056804f0eee1ae407f8a5d008e1424526404980f2006c00380130092100c066810100e20d8405c40dd815e02ac57d40cd990e2ba447d8cb08173100c22a86d305b251ec30f407180e22c2a024cd6f19de2c9465482e1015211642ff804880f3006c0098007077229dc026c40313ca53bc526401b809a03ec00d404d809a384400d404d803600c40098007009a01e4088840301722ba45858b2929ba046a065c46708a2086c36885ab0b7a02f41da8608817300c400d804d05ee02e42d980cc8173001c00980310036013403c81110156032c20b840308aa02e494280a70b8e1eec1ee83010eb2348c6928b910f5e140205cc007002600c400d804d00f2044420180b9299252543cb40cb800e004c018801b009a01e4088804f0ed61ddc89686b901ba032c5748b0b0237535c19783f504121dd456040cb800e004c018801b009a01e4088804f000e004c018801b009a01e4065811185ee347c5928ca906020b6431c83bd1ad902f62d585bd02f901e6026801b08fe00c2026c01b0026001c0808111009a001c009801b02220404027876b0eda1ddc89691310d72036406e8079017a2c2c560828106ca2b5a05ec04f0ed644b401880131c0a02f2088c1011ade347c592844905ba0c0422c80c50c3d0136224947b28661b4c658401b803600c4026937108d6004c0878a7d14ba29ec2a5820b0412080c4fd8a13280a28a2087c5a50061013600d804d0206041e89a8030809b006c006c0310026001c53b89e514761b4c52e800d088a1fb2006ca3b0da62974348800d230228a200dc0310ca2004c00383b9009a29dc027876b0eda1ddc89691310d7229fc52e94c913ca039400d8a7b00f20a0450991471451006e53f83b9009e1db489894610b1e514c295876b225a53244f287770d7228ec00d94d714fa0bfc7a585eb1452385496d8a7b023e01e428b8a1313f61e9c14793a081bb2ca4a648d2281b32cb4a648d26817b53240068c4c80f73494a648b2a80a7102c26c404d81fe0ee4003801314ee013c3b69131009a29ec53f89e500f2003450984ff145101361dc8007002629dc027876d226229ec018801314fe006c03c8a7d0106284a01ec0ff164900c601880131502001c6b8803d1a5203ec59786d319663844540403d802605d4018c031007a004c003805300f6013407d8a4c809b100c22b83090bb6013420b877a80f7004c03d94cf017a38445748f6b190d02f69ec86d315f5014e6b58d1f19de014c05e8b24818b10246a340538606115c70c87df05d20b5c16d82d9041631846038ca902362e9a01ec03d0062031406c805301f6004c03d8e110026))))) (q (q (q (ReplayFast.packedGroup 6 0x324a6d80e9245e414206fccd905be168c69584630642085418380e10ad64a1407381f30b8e1c7c0cc85e1083e1c92042c00902023364690853718a207f40428d370536037c0cd81fd042a0c1c16f80e11d861aaa006c009001a03d61308c98818b2c3c031c10113d10036004800d00c6298417586912722517c9d640638012195c08080631a6e45f4882854c80c7040469080c5040e018a062c5370202031406fc79b233e3452062c53702021c0c38b82b900c7029c5ca400d801a01363a38a60801b04044a08d2118a2021469b804d001a34aa026c30b0a6e0b7c3cb84070dc21b9437187030e2e1adc36d82b900c500260048d73001229e40048c090012013407d8b26809b01340048d7906060b6c192845f069e4af438e872f19e2318c89687971ad210e40088348817b2bfc59894170c722cf2026c0fb009a38f416d8009010a35d405e8c63250a171c6a4840d037102f600480fb164e01346788e3d04120b6c193872f225a4764054841f1c8e0cd4655404d81f6002459382db1d0e35a4006c64f083a0e2c1cf825c801300245468009001a03ec59d400d8012306c16d800d010a366402692bd1a0101360068009010a366417b8451183603142da94bf04320a24026852b048231d408b80bd033612941b492fa818b306c65f8d9908be0b6c057c5ff013e1b4c21f8d848013002450b800901be30840578bed018a0c0c95e80a91e6a0ba41528ecb0dc62f442a780c78e3e3c6412a40af8012037c610800d015e031607d8ac4815f114422f82e917a201345ef82d90da617fc608806b813e10fa026c2190b6a0a2432192f68013003416d820901ea00249dc804d00d62a4c5288329021e1cbc54181e9145a0b2c46e406b85b62a4c4f492bd14a1013607d80f500124ee410482db001a0134a76872f225a01ac0578aff021e22cc598406ba7722d043cb88b31b1501369dc82090a6e0b6c02681d300d653b4397912d015e2bfc08780bf80762cc2057cf350f2e00ec67d406ba772082416d8b411a0e331407080a928aa0854361872f0e6244b438d87030e2e476407782550572107c26d804b0e4605240ce927a809b4ee4104804d29da1cbc896806b1e6a041a035c0af15fd01369dc8b411a0e331463d80e128aa013402ec72f083e50b2004c0090636039408e80f5001a193c06280c1017e082429b82db10262a4c51f8a830606515422d92830e5e1cc439a854f0aa215543e587030e2e1bfc33c82c50ba627fc1ae81bd02320234045806b25f606640fb81410302060c02e84f70d59031616d80a1945a2a4c38e845b02a1002608e80f5001a1c24004821905122a4c4f480c729da0c6496740098e12082429b82db13d253b44098a93147e036c398845f018e03142f887030e2e17fc99c931f014227fc1ae81bd011a002208ec0fb023904a68a79454823b003401d80f50e120bdc07182090a6e0b6c006864f29da1cbc398912d0e06047410c85b50512471c1208319022e4bec0cd8c7b15b62464635411d81ea1c24a7687310e2e1c0c39787cb225a14dc16d800d023a2d045988aed1e8a116c15c8adb058a2ab208ec797003604c465a40f5801a1a3c46580df01ea209c38885c70d1e1dcc1048a3f15061a6452840f5864a040c06fc0850019036e1808a3f02522a0a006c0db001a047206dc0df01ea2a3c00680db01ea27a4104853705b6089439a86b701b103d600680fb167a14dc10482db01b638f419487350d6e467c58d40db801a037c06d811c81bf003407a40db801a037c104853701b6003419787350d6e467c0998a9313d20cc40a8c0c1150504ce07d8b1a81b7003406d811d967603ec54640db801a036c07acac501f6285a06dc00d01b6037e54780fb1679036e104853705b60c74327832f0e621ccc38186db0d6a037c17882191c2227a496a8df90182027c0cc8a830376101c08b87f71e9e036a06fc0df147e03ec57640df84120cbc39986b50e6214dc06f9285014e146c2e380f5150627fc203937481eb1c5c38180fb05722ab206fc53704120cbc39a86b701be219c2a7857a81bf14dc104832f0e6a1adc8cf87330db61cc438b870305b629b429b80fb0572218c56d8b31080e018a03dcd8b257a33ea00dc01b18d50036006807b197e0cd4546407b81ea003403d8e1117bd01ee006830129da1cd435b8e11041214dc660919f1941003619280ed0446003414d807b0d3e1b4c08193991b6203a49d490f70226167467d407b801a01ec18082d906561cd435b872f0e364a142e3867d1a022fb468185370412467c672407b86020b64195872f225a0034111807b01c21bdca1f80de80f7088c19280e1001a0a6c18082d906561cbc896807b041204747618c77009a340a03dcbd1017a01ea08ec00d0412047203dcbd117da4764054807a823b0c0416c832b0e6a1adc397912d01c214dc8cf8c5b19ca476420f804c801b003418c82d9064a0c04327811d0d3e0cac398871701ea038c22882f7273236c42d580e90b1e12f41088213254e08ba098cd8b1b0a2a0c608845f0cf24ba49df85370b8e027c2a782b922b62ec2094c8030f2d047600682d90602029c28d832b0da61cc45d88d851506304438187170a6e0ae2006c00d0da60c9408e8a2d022631aa08ec2d901da0c9400d8113151a031454941138d3e044a00dcd8b0036361205ec20303f6) (ReplayFast.packedGroup 6 0xbd42e0807f25b1007e00f809718ea07fc5dc401f98a234d41008b948037040c708800f801e03fc073800f0012007c17a80370036322c6608aed041a33143488245196a174412c82130b4a10dc2f6401b801e040401b801b14a2037c5494037806e007e00780e7001e03fc00781010036007a010c00b0139007e00482f5151e2a3451689e91526117c2ac8dcf0fa21f4c35a86b7004229b200dc747001f006c00f8c99007600240d1803719b200e469d810327b20c7c695800f03d900ee00480fb0eea2c3c66c803b0122021469d403b80121dd466c80fb161e4e24043401f803e28fc00f8009003600dc52881a302060c7c0f6814122721b0201bc7750011007e00d801f0012024436881a30c0a00dc134813d01f61dd471e82f522ae00ec0228aed198a02a479a8ecb257a1b8c2a782a5018d011600481a30c0a045c368808905b208541158717261500f60bc81f08077024471e81a319162bfc68382d901e60cac36981530e5e33ec3fc940b04be00f200fc0090036068c302811701f61dd471e86d10112007c01c86ed0b1e011406c8aec80734e24004401f81c60bd464582d906560114398858f0e2e1bb411582130bd9006e00d801f18a2298469a8cd9001203ec58780a900721ffc15a8d3a807334d407d8b0f19b234dc0438cd919320c1400486d1011203ec58794871a56119c054845101c60854056836b10f6099c05081d10db21b741e0912d0e361adc3c280ef04aa14ac0f281db0af5007e00d801f191630c465f8a3f0406002407180fb08a21b44576808905d2331404787ff08ce33041998cb522461ccc056836b10f6014436d826700e1007e00f8039003600ec00480f9014a192c30582d91c5e2a3451694d70e3a156439787310842116c3e58717021619dc5288a79150617542ec80790966085416c86570ade08ac25887570f46166a01dd2e50073006c00f800908a20b643fe80390da600ec03d403980d6029200fc01b009202544f4801f00362a3451682030d3e516200fc44d1c5e28b416c8a8d04061efc39a86b70e5e039400482f50cd6007c43d82b11c2a159401c86710a56037200fc71b151e294400f8a82812b4b94024c2d9003638bc00482f501f61b44044804916762cf456d8aff0f2a080c10a872f0e66078c09486db014a163c05e8db105620282024c01b0536028c00480ad08a203ec0718e2f0da6535c024872f0e6621ec38d86db012a0282056c5410b7a1e12050c6d10112023c1b5846100e2014204ac5c704ce19f46834071874e20c49dd83fa809331ac6c282030192399c67d8c6b1cc6391a023c3010092535a022c2d9008e0caa00dc01b008a006c0388095014201ae07d8b3b15da2b6c16c871d08b602fa00dc071012a03b400d810318a234d42ac8ecb013e02ac21f8d2a8037025407680710206006c65f82d908be02ba00dc45f0ce60ba461882d90da617fc035801a80e301c40228071012a02b4050ca8d145a19cc101832f0e5e1f2c7a280a115da030465a40a185b202844f440ad80e2025400480fb0da22bb408d808f018501c604a80a314c219cc6288d3527821f4c35b85591a6e1a7c9cc852b00e23452051c0a3151a0ba451640a381460ba461880c50712500a051ccbf1b2a500c306872f0726361204ac0950146002417a8639014b2d0407d8a928147025405188cb1a75028e18088cb198a31ec6cc82d904060c9c397912d0f2e006c01d8a92812b02540518d3a808b011458740a394c2032c0044095812a028c226800913d22a4c33580a50abe159433f80ac8147002407d80cb1681025600483010146366c6ca8cc118ee080ca2a872f225a1e5c04a8d868147002405180db012a2a4a06dc0a30012023c36880c3819601441d386ed01860f0415440a381d2036c0518a8c81d3002436880890666032c6c5405b9e1a080402d40dfa90227a206cccc1041a3312006c20d1b290026004800d259a34d2031cbbf1b36341c27d8eea809b0a1410c94a30a262d8427086fc801b003407f800d0012011607d8a60801b003450b800902022fea010c4f9081a186c2c7844d0ce214ac038400d809a018c026945d009a008400681010089019e79a86e70faa08349e08c76808b2a3c1068a50804301340108219050a019c00693410089019e0268021001a04041888219050a03640338a8e81b30bac400813a80cf0a1410c83111d8e1e6451681fd14f214dc06c400d809a00349134021809a003406f8067147e0104549934105d611349cd833d004227fa033c04d00ce039e34a804080cf013406f800d1526039c51f82df0082117c18880e105d60cf4226806718c607f42ac88491d823b2c85b821310f6027c895827880cf0b7c22f80e10c9e14dc02f806705aa084c4248a2c81cf0c3c325831101c203140fe819b0ab24f0476587cf0fa6027c055870b196a079ca2280410282084c19e827881bf040402640c598d646ec63b4087a21e34ea026c0870012003469d8b0f1932013466c8a61010b169c69586b3007634da026c009001a34ec02681030076044a026cb0f0206326417b8d2b12321b9c3ea86e10e2e1c0c8dd8d3708be0c3c8e5852b0cf24f0415c85c718a24ce45ca400d801a44d40048a611c220036004800d0e8e2fea006c009009a0024062800d0202336405480f50cae021406f8d3722fa1d4488293991b62)) (q (ReplayFast.packedGroup 6 0x4c37e8105008607ac0119347204e015e21981128087004c37e815d0136247a009c01304ee024c00980050002134414282e509fe19fc0f580230c3a1a5a011c14f02b6086412086d50085004e002800101fe1344142821905ca0c647ef80230cfe064c962921f0482015c0f685270d2e18943118081098e004a0c9c67f000217c434b402381fe001404d84e70bfa49b490f4005800a008c27384ef03e1008e1728219000a0a14121858723aa0c640c9936b042100161728285000a1bf448f815b02ba008c20a81eb01370a1493682e5042249b407f831927d2487c04d848e81270a1493682e506324fa4281815d0422024c322421184320c64002824323aa008c2d782108093028c11081bd040a095c06c83010f2e44b4024422184420184065422182760364051820504c6083c17480c10442148c2fd848b03ed0886105816b044220ec7d54263814604ec06c820504162224060869d08be0cbc3ef872f03aa16dc130c2290e41097e26b929a84bb41cc81580d51f4d0966871904501aa3eea09dc0fb021a037208ac115212501f616d807d06550436000813b04b203ec07a82ff0219096e143836284b303ec12d813904b204ec12e80fb060604b40b483670f92082c35c81130a1250140f4425d84ba03ec09e425d827603ec12d825902720c0c7299378827703ec07f813a84b703ec12c80ff000238149c4813b0452394ca2987c90d7214240f442598002095e07d81f6844b117ca1b403585da04bc01a41a5844a039c18581b080d30694034838d10a9094e07d80dc84a30004102420786063b5a083c1070416081c0b0424b84960584101821c849b028c101820e849707f410480e6848f03ec0994245880e1e1a11fc00102e50176054832f00ba391a11ec11d01ba4e9409441959f46411c06b9016800b0b34002823e82170004350410782a20564104810a8027004c0ca8fbf020d04360fb812d01ea0374729810c847703a429980f8800f001c7414037800e00da00fc007003d00ee003803a8003001c0004239800e399a020c007008108de00387088467001ca35422f800e511a114c007256d08960038e3c8443001c771421d800e2f4210dc00715b5083e0038c78840b001c6cb41fb800e35da0fbc007152107ce0038d7483d3001c52841e5800e33c20f1c00719c9075e0038cd883ab001c68241d1800e30420e5c0071a9d071e0038a82838b001c6b441c3800e34aa0dfc0071b0906f60038d888377001c58d41b9800e27a20dbc007164d06ce0038aec8363001c58741ad800e2cea0d4c0071a4106860038d148323001c69a4183800e34da0c0c007195505f60038cb482f7001c64c4179800e32fa0bbc007198505d60038bec82e7001c60f4171800e2b120b1c007181105860038bfa82bf001c60e4159800e2d6a0abc0071559054e0038b8882a3001c5ca4149800e2ef209ec007142d04ee0038a608273001c5494133800e29b2098c007102504b60038a788253001c51f411d800e2a3a08dc007177d044e00389fe821f001c5d4410b800e2ee2083c007173903e60038c6281eb001c51640ef800e31aa074c00718e9039e0038c5081cb001c63b40df800e35ca06ec0071519036e0038d9481b3001c59f40cb800e3562063c0071a7503160038d988187001c6bc40c1800e367205fc00718f502f60038c20816b001c6ad40af800e3522056c45f060202a495e91d9054a498a052c1a3284e455a051c0071a71028625a92a88067194c32a8032813b12ec10740999dee15e204bc31d013101ce0708072812b153c367400986160022048d46d0ac20b1a043c2dd26f9021618c93ca809b0b94026407f85b24e7a029c48700a501ee0038c3080f312f42e2407785be04649cf4073842a47146fb4071863a0a0a035c3190346038c1194067a25e0d3a031c39b03e1010e10c8043000a0902009cfcf0026129c1b884a280b73fcc4149465219101263978516808b3d4c849403f8ab2098a01ac09b25bd00c6096949a803b038405481d501de076c0eb93a68037192416f819b06164d24345400f832607ba006c2e10c9250d2004c215028637dc05a926280070c742f5940f02f5000600482f5001e003407280010346257418f8e250271000600680ff001e1dcc00d8009001e00340188035003e03ec0008a51000618fc74a803f02c201547da801d202a03547ce403fa036422c06b8faa800716d430582230cae3a5402240018012003c006803125b211341a1801b006a007c2da860b01f603b411181af0cae294474a80450c7e189c1b7800122fe4dbc92e803e8003416c7fd908f212211ec2c187a10b421b34000800300ed011685c908908f645fc0b193c709ca058402a87a1215e132485d90b31f6640dc8f483d906f61e3201fc43125a500de9598d148063003c3b9801b003e00dc14f869f001a11ac9ed8009089a00c401f90b2806f1a7c0068009001e0bd432781c4803700240078397001e1dcc004800f001a1a7c9ed844d08d601cc3d9400d801e002400d84ff001e1dcc004801b006e003c02286950d220124216800c80932b6c5a08b3d00922bfa006c05b001a366463d8bbf04020cf4031405b988234046818d0717121564100826480932ab402d8b3a801b019c00640458522202201dcd9904162efa01cc2c3034e0b1a01bc009001e086400d82850622) (q (ReplayFast.packedGroup 6 0x1f0c89687190f2e08b40e3811710ce0724050885a806314ac0e6401980f204f41739391062203fc0dc81f7051608646e580310d2604742c7830b008e006401a85c70bf6071c0559357080e1b8437187bb22621ad420b86130aea196a01ac28b024a096c1738311264a1bf43a480bb00aa00d42b6401980f204f41739391062203fc0dc828b0432372c018869304b6023c23380190cfe15949928749091e4ca40954031808e04e434b85591d9618742c64019823a08646e5825b10ce1a341aa81c7078217e42038ecf0062006203cc28b01fe06e418581f7008e1924119831105c607f40cd800d02520b9410c815f225a1c1c76387230f2e04e40e385fb012a219a006c19b008e07f40fb8535035e06e418582330446003485a87cf0fd24f0409c80db023a01e437c415f8a6a1c043de868b1dde19720a6c17502be083405e410d821a03a207dc0d901520752074c1e9015206e2072c16b09f6080477540d7a17e43040998fb8802706a400981f281a3515419382dd02ed018e93e8062816703a4072407f83e2433c30780dc804f009c8338fa500fe0044831407f80fe41a47d2802720ce12e499980d7203101fe7d280270196419a035c33d0d41009e0139069016639e47d28137029a419483183af07320e548da40279f4a009c832813320c60efc80c8fe500c2034483090290c8246f47fb878b20b615a48364027804e138c035906b20e200041cc839b04521a5c3d6841307d21a32035c6cb004f18ec838401382c605b400981e5004e3844096402785fa0b7432481810b2a085419581cf00fe1cbc096841b022e1c8c0cc8604802705b40b1812d031a05fc009806b1d2603e40ff810e802703ec0db818d0302165416e860b29ae009c39884450e2e44c41a08013011205e20c6c301027606da0bfc2dd065a1cc438b844f1c220d040c080891b6e16540bcd41d046105b600081fa82bb029c023853502c20744743817082b70b8c09e401186fe00420a6c3810021052e1a9801082871014008413786f6004209ac379002104ce1ba8010822b0dcc00840cb87060042039c30700e5027634980ca80a70444291404b8096097a019c4e50139008624a8052803b0c1400e401b81c2006a00cc0330031005600a8020822304ec08840ed81da01ea088c6210bd207d2082c105008d0126024814881a706543a680d301aa3e7a082c10d020503f60648239207503de06482392079032e002854d05a204d43a1406180c20042042c17b0386021406340b58dbe03c2008c133002204040d040af860616dc30140118002032c16e8247037603f41d380f7016a02bc2fd846323b6000419286a108220fc40088132815f078c00080cb05ba02bc79240fd9d0e072a07bc00101960c0c16e832b015f1cc489880af02d2011a076c21b01d2039436980f50e9603ba074c0f501da03ec07440ed81fa0404074c21b01ce009c22580f881bf0cf473940dd8476083a06dc693008103160f4814301e9029e16e82e302c101fe03f914d1021024e025877904bd011e06e8101008d017618380e10e46066499b404784a606b402e809303220b6402386f7257a031202ec00100ba03a4049819105b2222474381be80bb064406f809305b2011c37b82fd042a017400e864904a1024e049817901be384497240978642047c0074047814e05e4049819105b2094c0d6800101ba011c36981bf0bf6122c04b40a781ba029c38780da814f0004076404783220c0405380c50d3a044485e804701d1029e129809304a206b407b80a701b503de049819101ee09440d682dd018a117c10385c71d0e04540df40f781ee024c0c840f78002094c0d680f704da025c1448179020a045624580dc820b1b4c0df4097864a025a07bc253035a094400082dd064a3a1c0df91db0b7e1a82076c093040a029c06fc2530359029e0c880ed020638440bc80270896037a049c10101b902169ec81d680b7065c9c2818c80af13ec30a401385c247943308595089607ca002c101000a068c15e82e700260c4c0f682bf04e10016053811300ae0a340098669000a42f4875817f1f8500160028013014e015c3348625026e10ca02bc057000a00040424057814e03dc00980050bd6015c080805b0e52024c089405b80ae004c13583e70202029c002826b00b6044a049c23d0279015e00986810cfe17ac05380f7000a0c4c080833b067a0414713833d0202000408980572756024a02bc10100ad041600086fb1ee612ec25a9157022653dc082814d0b2a0f9409e410582be14d406d40a7820a029c08a410585160c4c082833e822b0404145814f0002004c00280ff07ce1c4c1648af90d2e17c430e86230c4a0d2c0c785491b560f2a082c2bb0e2503de000810103ed004e0028013067a010202dc05b214e026e08a914502da03da042c6970081004e08080050252000407f8013010a0f5c18c8101000a07dc08981b901ba026c09c86510fea219c34683770676071c21b823d023a02ac09e84fb0b2a068c13987e12092052c826409b820203fc0dc800103ee4c64021c7bd280204b2009c013000a0102011c1711d9602f2009c33b000204040028013090a008c0a781130086024e11490b521d205fc7e040438226121409490a7045241dc08c813c80470c640f681eb23f9004e18c81a3057a1dfa002c4ff05ca0a1408084d1000a) (ReplayFast.packedGroup 6 0x24c95e8171272e06da049c0bd272e030a047c175272e079203dc07b008d023609d808c80f704ec03d81af0026022c046c1d70306031c10681b08117016c03f82dd0103454c0b4407b8276013c104807a809f01fc09d81d70306031c0d881a9009e058203fc13b0002028c06c80c100fe05dc0178081257a0752040c00100fe0304023800102ee00bc09d80d908be028c38e804d093a012203fc001018204ec06c845f014601fc0238049020a3a4c321823f084a083a03fc0010182011c00081d50276036422f80a301f61f7c0568ecb049a0504951405b8276016a03dc14d02e101e609d823680ef1a74014826080eb0c0403380f0803b085400e40738f921ae43de912d1e4a031c79a81b080d704ec32c810280bf43ac870811521c901760d3808123f9016e11782370361015e04483408097083c059807a805f0b6417080a28053041c02340118052004425c84b521c243c485e8fc3026643941cd90f30ae2011a016c02b021500a6014802b82020022014c50f02150046008802900ba017c0c484b5073600ac0ef81db214900ae02e8189073607c402d805701f10046014805b00be12ec28784a102d6004403c8fa900ae06d40168f928023004402d802b005e017493b802900b6017c0c484bb0a1e05ac03c905f205e076c039873d1fd20194058402f80be016c015806a8023143c03c80110052016c02e805f031212ec0b58fb11f5201d4375877900960e6c7f1401180b612ec008907f00be016c0088189214201740da802f07364452014c05b0a1e01dc008802900f2402a014c50f00ba01fc03b805f031249dc25d84a100f2104c7fc8fff1fea0fa40da8029202501fe25a8079201d01de02d805d00be062425d84b502d63e5c7ca8f9900ea1bac3c9839b00ee3e6a02dc50f00f212e425a91070002016a03cc33d021501de2b8851d03ba135c2ae406b894205ac25686f3234a01aa039c4a100d7015c1ac405f80d6062425c84b5067a017a035c189097212d4287810b00bf035c1cd800100fd015e287805f052212d400082230296062425d84b9094205ac350805b210a015c854812107361bac80780932239017e287805d000221ac0c4839b03e201ac020804280bb000402d84b9096a143c000806b00ad016e4358228808b0a6c02240579fc2444409991068087010c023404d81da083a021c229090a092c867403582e21b240e840318d9205f200cc05301b20036107935703790026082800d03d200040fb8009027a006407a813b0372010c08e80a9041a04e401a871b250a00c49ea4043803203d409d81b9001a07a40218129062600040fb800902b604f43fd86930272433401a4043803203d409d81b9009a4cac09c845f0085013600681e9042a006407a813b03720c4c00081f70012056c09e8649023a011c02e87bd0d89010e00681e9042a006407a813b03720c1c1198313000207dc004815b027a192409880a90bc2476402e86e10dc61b9c38a86ab0e3e1f540cc819f033a09540a084db03de010c2a78113277e0a5c09c86930222011606490508087085408c8077028a08ac10b808d01161ac200cc00d03d200640948009027a066c00081f702b61924021811d01fe08cc99e87bd0d8a011a021c019025200040fb800902b604f4324800d03d2010c07f81b8808708540cd830501c201cca2281c70dc2044479a81388033003407f81b90032047402187fb0d26011c09c810d0569010e18b81390582006408e829301fe06e41728009027a066c00081f702b600340f4824f02be011a00cc0ff0372002409e819b000207dc0ad800d03d2006418b8139049e00d63de939702590066004813d000207dc00c80470a6a07f424290b4803303fc0dc81d3001204f400681e90522044c074820d018a07e409c8045232e051c06f400981fe00340f48009023a06e4106813900324e2407a4019801a03a40dc81e90012047400081f70c920064094821505c207843de8e530e750066004811d001a07a40dc820d0272011c01a8291003100d60e98317001a07a4004811d0226031427d8201008a21a499d80de80330024006804703a604740f480e50032044a018c5c71c7500660928de90d06016a004c2e7001a03fc0dc80e9001213fc149804701ea0ad409c831709d9002600680ff037207a400c80f5001204e479a86e70faa4f040234009803203d4094800d03d20d5c08880ff0226071c00481b88033006406d8138803300340f4813b03720c1c07483130252085479a86e30e3e45e412a400d8002003400280f4801b03fc0fb804703720c4400c8113040200d409e815b001a04a417284d104320a14018815f0d263b1c09c400d806a04f400c811301fe07dc111800d051a08f201ac0ff03ee011c00c8113040206e4188812d0a66017c01a812905c2500411287c30f8a04e435a86b7013a119c08e859509f6026402b403585ce03fc0238019022608040dc831104320a1475a8031010616e409c80810ab216347654031850a044c023811d009a449a00cc0ff03ee011c0dc801902520b840188139044a04b2018c1f7003204a41708311051601e409e82e701fe011c0dc82330062010c18581f70c9244b439187970426071c2fd808f04fa123c093880d032d00c600c8079027a0b9c9c88693025204740fb859505c203fc0dc830b03320acc018865d0f7a)))) (q (q (ReplayFast.packedGroup 6 0x17c22e801191120742007c04704120c94005800100a600d2005c325008e013c0058029049608240a7807280170004192869d04c100162b9842e800700ac00184e50022002c0278003000a062409d81111b5e08e406490451f4604d404d400b800a000c0a7802b008e002c125800f031242f2007c0050006053c01580470016092c0aa818902760004085863b0d3a014c6d7901d243e09647d981352161002e0028003030e000400482f31019001600184e5001e005c005800502ca3a3c080801f002a01042728e8f0041007e2688623123d002e00b800f00061394023813b267649f40b383130016015400f870d020200cc01382930ff618ec311869307ee08e404a825d012e15c40da80228067000425a81090a89009e00184e502ce015400b800f002a0104010c63b0c7a034a00fc00309ca059c005933b001e13fc426401780061394008400f80061394007801f002e144c08590bd020a09a40144017803e003c00184e5000219a401090bd005204141798027014a005c3434027803e003c85e8029020a0db402740218cd2007c00092850d39007e007800309ca3a3c00f8fb3206e42f4085863b01aa42c2007c00309ca024c9878021001e009c144862b0c8249f402783f7271200a402d4027801e008411180030126000402484e50066144c96584b9004e37bc0144027808e009c86790bf0a6614d4091400f8006024c1ea800e8043000c272930f01260a84320803f0042007c01c403f8542190400184e5261e024c0148039a086431c06a8fb88043000c27287f100d5004628c80110a21003e00184e5003e145425c80d6800700040158039001e000c010803f214e13a403b403f807e00ac001802100520004024800f0072011c09d8087011605640ab8151219e10ec31e862326fd00fe010800109090086001802b0276040c007803910d6008400f803f09d23ac431e863b00ba40741e98604807f000c0158021003e04ec0818001009200e4023869d007e433c2998085018606a417481b6807f007c27a852b09be00fc7088044807f011c09d80e7036200fc0634021805604ec081836d0071000e01c8021280a0084015813b02060bcc01c800f00220a3c02e81cd27020004001869d09be011404680e6808b01fc000869d008e04ec07680cd0075008601c800f103e0a3c015813b0002008401e80530bd613a413f834b027d00f6000869d0085008601c800f0022008401e400f8056042c0008045001e010a01ac0010069003e022803900560004007805300c2015c01ac173006a0582030c10b02760004024807d0052057486740578056000401c800f00a60c64022810b09ea011c008808f00ae07042b0811f050e033c10f80710d12027c2298061014605ec0c18245038501860858047027600041048075219e057406c4057863207bc0d58274801f00e418c8045005613d40008057002201cc03088c722c61fa40074061808e01fc29a810b00c23f840b7804700fe14d409d81b102f6060c063806d0d8a0c3c22f80d5016901ce03f80a7027602f40b080f302e10186023813b050e02dc87890bd013e15c429a802280af00ac0308045807221ac022831922be50148fa4045805604ec0818039008a3a4c28c40458056000401c805700a601fc0d780470276012c0228203036205ec063802f044a004a02bc02b0276040c02380011c22012c02282030362070c0c1830b089e015ca434045805604ec08182f30216000485e82a10316203201cc02b027602640858103007208e47088044807300ac04c813b0206042c048804f0002010c179886b007218140e6800100e64aa4092818b011a012a04cc02b009e0444048813b0472032404a80990137026c31e864120a9026e828863b208d026602380370286080c07740958276032411c805b0c7a40da048c02b009e002404a8091013212d404740998276013c08880c9047200041148097a0b218f48254095800201ac1c7826925510246085804f012a0244008829f005242f204ac10b009e04ec11c80c900b6414401480110316023c817905902ba06d411f40938c7a042a048c3210121023e00088c70fd2025a046d0f3217a077484d408b800205240238533021d021e04d863d0b3219ba042c00101b901f6000924280e7000442392ca80db165498e91e4806b04ec01a4063827606dc74381c48077018c03f8079007601ec061406380fe013c03680bf00f2011c101806280db01e4a028047017a0824031c3670185017e09d817106a205d2027c05f009e0186000807680bf0004036869d008e013c09d810501c6018485e801f0416076413481d703620234042812f0152414406485a9007a49f439591a700bd0186000829900c207641348659046a4aa41a080631efd018600f80611f7101b6027807f0276055c0a981510f3a046a02dc13b047201b2027c05b00fe013c043807302ea01f40f24073810e013c03f813b00e605c40db844b0f6e011a039c07f014e04ec95e80730125021e03f804f014e04ec0eb81a90116011a027c087009e00040428295024a0bb40c2408b80e637ca042c13b0362031c0eb817b010a17942e3848b0011021e03f813b05ba022c0db81e5257a030a040c2dd0102011a03dc44b010e011a027c07b009e06bc04680130117022c023404f80b601fc09d80a7009e0ca43989131011e) (q (ReplayFast.packedGroup 4 0x460238001049a1924006813b0362039c0eb817b005e0072007c13b019208e4001805b01fa40dc31f903901963e82006ce110011002e002800100d10016002800104510016006802b000212140058003008e04ec05181b103521a7406380a70896433c0029118801b0034005813b000246049428485005a4cac08885eb0492189401b823920a500360048101001e0004006400f801e002c023802b0496039c01e800b027606c4023811108ce066c18580e10002028c29a80a70c9212140d480f71be60c742f580b90f7a153c383872326da079c1098151028250a2007c00b00560582005c001064a0044005800d8216010a005c13b0022001c007800b022200540068017001208e400d843b008d0036023813b00020364033800c802f0c9400581050222005409d8011000e003c00b801b8436066c0238535027653b439882271c2206ca00bc0470a6a04441a7843b0e5e1cc404f80ab0e0644c431980ef23e2006c0be401582760044003800f000205cc0b8821d03a224143cb4011801600041928e05008e04ec0008011002a08e400b843b00ea11740de4017801e005409d8011008e000406c8535090a03da00ac00b064a0004444401180160c9409d800102e605c40538e870021003e0058325008e04ec000824b041205cc0b880a7001e) (ReplayFast.packedGroup 3 0x400280030012020c005802f0222011c008c20300f6018a007c00500060024041810505e60c74006813b0002004400780ec80230014001800901060414179831d0002039c007c0a52309002e0048111000a000c041800d006205ea004c0090202000c0008053000a0bcc00681af008e04ec227836d01d6012c044800b000e080c068872f0e6244b4898801902d2004a005c13b030606c49c981c28007003400281af0006003c015829b0216041485e90eb089e0bcc0758fef1f86002c803802500a2019403786c70ef236ec84d813700b24392007c02b000a4e240888047027600040d2800f049a004416e808100c5))) (q (ReplayFast.packedGroup 2 0x1c1b681b8800f000c03f82dd0076013c05780048007001c0048111000a000c041800d0276000406c80a302ee1b4c0de4007800a000c0048083020a044400680470276000400581b105ba0db402680070021002e00280030012020c08880470002002c017800f0026070c9ab86e1226237cc0d440138616) (q (ReplayFast.packedGroup 1 0x6c4006817b05c2117c02380e7286e06a2000c003009e01fc00680470276000403c803b05ba001c02682030e3a0d9c22f81b6800f000c02780050276) (ReplayFast.packedGroup 0 0x158003009e0014082836d00060004063807f0276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36295 : (runProg 6 (evenMask 217) (s36295,get4 s36295 0) p36295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4148 u14 14),(R (R Z7111 u71 71) u88 88),(R u1 Z3 1)⟩,⟨Z1208,(R (R Z5084 u14 14) u120 120),Z1208,Z1208⟩,⟨Z2248,(R (R Z5464 u100 100) u102 102),Z2248,Z2248⟩,⟨Z3047,(R Z6080 u70 70),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),Z4254,(R Z7556 u64 64),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5164 u14 14) u102 102),Z1411,Z1411⟩,⟨(R u49 Z2505 49),Z5585,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3243,Z6362,Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4450 u112 112),(R Z7753 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5254 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2649,(R (R Z5698 u112 112) u120 120),Z2649,Z2649⟩,⟨Z3527,(R Z6520 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z4604 u102 102) u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1834,Z5350,Z1834,Z1834⟩,⟨Z2893,(R Z5815 u102 102),Z2893,Z2893⟩,⟨Z3773,Z6684,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u14 14),(R (R Z7237 u64 64) u88 88),(R u65 Z34 65)⟩,⟨Z1304,(R Z5102 u14 14),Z1304,Z1304⟩,⟨(R u45 Z2305 45),(R Z5502 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3082,(R Z6132 u71 71),Z3082,Z3082⟩⟩,⟨⟨(R u12 Z513 12),Z4306,(R Z7617 u64 64),(R u12 Z513 12)⟩,⟨(R Z1465 u76 76),Z5193,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2522,(R (R Z5612 u100 100) u112 112),Z2522,Z2522⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6408 u28 28),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z907,(R Z4498 u120 120),Z907,Z907⟩,⟨(R u93 Z1594 93),(R Z5275 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2708 113),(R (R Z5720 u102 102) u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3578,Z6558,Z3578,Z3578⟩⟩,⟨⟨(R u29 Z1057 29),Z4688,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5379 u100 100),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R Z2971 u42 42),(R Z5870 u120 120),(R Z2971 u42 42),(R Z2971 u42 42)⟩,⟨Z3842,(R (R Z6767 u68 68) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R Z7341 u88 88),(R u1 Z89 1)⟩,⟨Z1355,(R (R Z5123 u14 14) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z5527 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,(R Z6188 u88 88),Z3098,Z3098⟩⟩,⟨⟨Z557,(R Z4356 u120 120),(R (R Z7659 u64 64) u88 88),Z557⟩,⟨(R u93 Z1489 93),(R Z5213 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),(R Z5644 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3353,(R (R Z6450 u28 28) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z936,(R Z4533 u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2778,(R Z5749 u120 120),Z2778,Z2778⟩,⟨Z3635,Z6594,Z3635,Z3635⟩⟩,⟨⟨Z1121,(R Z4714 u120 120),Z1121,Z1121⟩,⟨(R u106 Z2178 106),(R Z5412 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2991 106),(R (R Z5988 u28 28) u68 68),(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z3875,(R (R Z6834 u28 28) u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4232,(R (R Z7501 u28 28) u88 88),(R u12 Z161 12)⟩,⟨Z1388,(R (R Z5143 u14 14) u112 112),Z1388,Z1388⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5553 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3182 u64 64),(R Z6250 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4388 u102 102),(R (R Z7696 u28 28) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5233,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2603 113),Z5662,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R Z6484 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z983,(R Z4568 u100 100),Z983,Z983⟩,⟨(R Z1786 u39 39),Z5326,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2828,(R (R Z5785 u100 100) u120 120),Z2828,Z2828⟩,⟨Z3724,(R Z6652 u64 64),Z3724,Z3724⟩⟩,⟨⟨Z1160,(R Z5062 u14 14),Z1160,Z1160⟩,⟨Z2217,(R Z5439 u120 120),Z2217,Z2217⟩,⟨Z3026,(R Z6024 u68 68),Z3026,Z3026⟩,⟨(R Z4123 u14 14),(R (R Z6877 u64 64) u68 68),(R Z4123 u14 14),(R Z4123 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4155 u14 14) u102 102),(R Z7154 u71 71),(R u1 Z18 1)⟩,⟨Z1216,(R Z5088 u14 14),Z1216,Z1216⟩,⟨(R u12 Z2260 12),(R (R Z5476 u102 102) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3051,(R Z6090 u70 70),Z3051,Z3051⟩⟩,⟨⟨Z459,Z4265,(R (R Z7567 u28 28) u88 88),Z459⟩,⟨Z1443,(R Z5181 u14 14),Z1443,Z1443⟩,⟨(R u113 Z2509 113),Z5592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3260,Z6378,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4458,Z7776,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5258 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2653,(R Z5702 u120 120),Z2653,Z2653⟩,⟨Z3538,(R (R Z6530 u28 28) u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1024,(R (R Z4608 u102 102) u120 120),Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5358 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2933 113),(R Z5855 u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3797,Z6696,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u14 14),(R Z7308 u88 88),(R u1 Z38 1)⟩,⟨Z1327,(R (R Z5106 u14 14) u102 102),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z5509,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3086,(R Z6148 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R u12 Z518 12),Z4318,(R Z7626 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),Z5197,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2526 49),(R Z5619 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,Z6416,Z3320,Z3320⟩⟩,⟨⟨Z922,Z4507,Z922,Z922⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5281 u102 102) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2731,(R Z5724 u102 102),Z2731,Z2731⟩,⟨Z3595,(R Z6566 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4695 u112 112) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5385 u102 102) u112 112),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2976,(R (R Z5956 u68 68) u70 70),Z2976,Z2976⟩,⟨Z3854,(R (R Z6805 u64 64) u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4208,(R Z7347 u28 28),(R u1 Z99 1)⟩,⟨Z1359,(R Z5127 u14 14),Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z5531,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6200,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z4366,(R (R Z7677 u64 64) u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z5219,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,(R Z5648 u120 120),Z2575,Z2575⟩,⟨Z3373,(R Z6456 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z959,(R Z4538 u120 120),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5310,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R (R Z5756 u100 100) u102 102) u112 112),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3642,(R Z6600 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R Z1143 u88 88),Z4722,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2185 106),Z5419,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3002,(R Z5996 u68 68),Z3002,Z3002⟩,⟨Z3879,(R Z6842 u68 68),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z4236 u112 112),(R Z7506 u88 88),(R (R Z244 u70 70) u71 71)⟩,⟨Z1394,(R Z5147 u14 14),Z1394,Z1394⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5558 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3205,Z6258,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4406 u120 120),(R Z7718 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5238 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2613 113),(R Z5669 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R (R Z6492 u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z988,(R (R Z4576 u100 100) u120 120),Z988,Z988⟩,⟨(R Z1791 u39 39),Z5334,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z5802 u102 102) u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3756,Z6660,Z3756,Z3756⟩⟩,⟨⟨Z1172,(R (R Z5068 u14 14) u112 112),Z1172,Z1172⟩,⟨Z2223,(R Z5445 u102 102),Z2223,Z2223⟩,⟨Z3031,(R Z6034 u70 70),Z3031,Z3031⟩,⟨(R Z4131 u14 14),(R (R Z6958 u64 64) u70 70),(R Z4131 u14 14),(R Z4131 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u14 14),(R (R Z7169 u64 64) u71 71),(R u65 Z22 65)⟩,⟨(R Z1227 u8 8),(R (R Z5092 u14 14) u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u106 Z2271 106),(R Z5494 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3066,(R Z6102 u71 71),Z3066,Z3066⟩⟩,⟨⟨(R u106 Z492 106),(R Z4278 u102 102),(R Z7576 u88 88),(R u106 Z492 106)⟩,⟨Z1450,(R (R Z5185 u14 14) u112 112),Z1450,Z1450⟩,⟨(R u113 Z2513 113),Z5596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3294,Z6390,Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,(R Z7790 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5264 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2675 u100 100) u120 120),(R (R Z5708 u100 100) u102 102),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3547,Z6542,Z3547,Z3547⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4618 u102 102),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z1945 u40 40),(R Z5364 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2950,Z5860,Z2950,Z2950⟩,⟨Z3816,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4190,(R Z7320 u88 88),(R u1 Z43 1)⟩,⟨(R Z1333 u28 28),(R Z5112 u14 14),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2318 109),(R Z5516 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3090,(R Z6156 u71 71),Z3090,Z3090⟩⟩,⟨⟨Z524,(R Z4332 u100 100),(R (R Z7636 u28 28) u88 88),Z524⟩,⟨(R u29 Z1476 29),Z5205,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2531 49),(R Z5623 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,Z6430,Z3327,Z3327⟩⟩,⟨⟨Z927,(R Z4516 u100 100),Z927,Z927⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5298 u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2743,Z5741,Z2743,Z2743⟩,⟨Z3615,Z6578,Z3615,Z3615⟩⟩,⟨⟨Z1096,(R Z4702 u112 112),Z1096,Z1096⟩,⟨(R u106 Z2165 106),(R Z5403 u112 112),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2983,(R Z5966 u68 68),Z2983,Z2983⟩,⟨Z3860,(R (R Z6817 u64 64) u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4212,(R (R Z7352 u28 28) u64 64),(R u1 Z103 1)⟩,⟨Z1378,(R (R Z5133 u14 14) u112 112),Z1378,Z1378⟩,⟨(R u109 Z2365 109),(R Z5537 u112 112),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6214,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z4376,(R Z7682 u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5223,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2579 49),Z5652,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z6468 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z968,Z4546,Z968,Z968⟩,⟨Z1712,Z5314,Z1712,Z1712⟩,⟨Z2789,(R (R Z5775 u100 100) u120 120),Z2789,Z2789⟩,⟨Z3651,Z6636,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4730,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2189,(R Z5426 u112 112),Z2189,Z2189⟩,⟨Z3009,(R Z6008 u68 68),Z3009,Z3009⟩,⟨Z3883,(R Z6850 u68 68),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4242,(R (R Z7511 u64 64) u88 88),(R Z270 u8 8)⟩,⟨Z1401,(R (R Z5154 u14 14) u100 100),Z1401,Z1401⟩,⟨(R (R Z2458 u16 16) u64 64),Z5575,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3209,Z6274,Z3209,Z3209⟩⟩,⟨⟨(R Z747 u16 16),Z4416,(R (R Z7726 u28 28) u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5244,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2617 113),(R (R Z5675 u102 102) u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R Z6500 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z993,(R Z4583 u100 100),Z993,Z993⟩,⟨Z1820,Z5339,Z1820,Z1820⟩,⟨Z2844,(R Z5806 u102 102),Z2844,Z2844⟩,⟨Z3761,Z6668,Z3761,Z3761⟩⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5072 u14 14),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2236,Z5451,Z2236,Z2236⟩,⟨Z3035,(R (R Z6054 u70 70) u88 88),Z3035,Z3035⟩,⟨(R Z4136 u14 14),(R (R Z7021 u64 64) u70 70),(R Z4136 u14 14),(R Z4136 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4172 u14 14) u112 112),(R Z7203 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R (R Z5098 u14 14) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2300 45),Z5498,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6122 u71 71) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4296 u112 112),(R Z7586 u28 28),(R u106 Z504 106)⟩,⟨(R Z1460 u76 76),(R (R Z5189 u14 14) u120 120),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2517 113),(R Z5603 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3312 u120 120),(R Z6401 u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z894,Z4492,(R Z7836 u64 64),Z894⟩,⟨(R u93 Z1590 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2679 u100 100) u120 120),(R Z5714 u100 100),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3566,Z6550,Z3566,Z3566⟩⟩,⟨⟨Z1042,(R Z4675 u112 112),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5373 u100 100) u102 102),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2964,(R (R Z5865 u112 112) u120 120),Z2964,Z2964⟩,⟨Z3826,(R (R Z6743 u68 68) u71 71),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4198,(R Z7336 u88 88),(R u65 Z70 65)⟩,⟨Z1349,(R Z5116 u14 14),Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z5520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3094,(R (R Z6168 u64 64) u71 71),Z3094,Z3094⟩⟩,⟨⟨Z551,(R Z4350 u112 112),(R (R Z7640 u28 28) u88 88),Z551⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z5640,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,Z6440,Z3339,Z3339⟩⟩,⟨⟨Z931,Z4529,Z931,Z931⟩,⟨(R u80 Z1644 80),Z5302,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2751,(R Z5745 u112 112),Z2751,Z2751⟩,⟨Z3619,Z6586,Z3619,Z3619⟩⟩,⟨⟨Z1114,(R Z4707 u112 112),Z1114,Z1114⟩,⟨(R u106 Z2174 106),(R (R Z5408 u112 112) u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2987,(R Z5980 u68 68),Z2987,Z2987⟩,⟨Z3866,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4219 u102 102),(R Z7391 u64 64),(R u65 Z130 65)⟩,⟨(R Z1383 u28 28),(R Z5137 u14 14),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2386 45),Z5541,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3175,Z6242,Z3175,Z3175⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4381 u100 100),(R (R Z7686 u64 64) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1501 29),Z5229,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2589 49),(R Z5658 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3432,(R Z6476 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z972,Z4551,Z972,Z972⟩,⟨(R Z1737 u42 42),Z5321,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2796,(R (R Z5781 u100 100) u112 112),Z2796,Z2796⟩,⟨Z3716,Z6646,Z3716,Z3716⟩⟩,⟨⟨Z1152,(R Z5058 u14 14),Z1152,Z1152⟩,⟨Z2209,Z5432,Z2209,Z2209⟩,⟨Z3017,(R Z6016 u68 68),Z3017,Z3017⟩,⟨Z3927,(R Z6864 u68 68),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4248,(R Z7519 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1407,(R (R (R Z5160 u14 14) u102 102) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R Z5579 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R Z6354 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z776 u71 71),Z4426,Z7734,(R Z776 u71 71)⟩,⟨Z1552,(R Z5248 u100 100),Z1552,Z1552⟩,⟨Z2645,(R Z5679 u102 102),Z2645,Z2645⟩,⟨Z3501,(R Z6512 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z1001,(R Z4599 u102 102),Z1001,Z1001⟩,⟨Z1827,(R Z5343 u102 102),Z1827,Z1827⟩,⟨(R Z2862 u64 64),(R (R Z5810 u102 102) u112 112),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3765,Z6674,Z3765,Z3765⟩⟩,⟨⟨Z1202,(R Z5077 u14 14),Z1202,Z1202⟩,⟨Z2240,Z5458,Z2240,Z2240⟩,⟨Z3043,(R Z6066 u70 70),Z3043,Z3043⟩,⟨(R Z4143 u14 14),(R (R Z7094 u64 64) u71 71),(R Z4143 u14 14),(R Z4143 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4151 u14 14) u100 100),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u1 Z4 1)⟩,⟨Z1210,(R Z5085 u14 14),Z1210,Z1210⟩,⟨(R u12 Z2249 12),(R Z5467 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3048,(R Z6082 u70 70),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z440 65),Z4257,Z7559,(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5178 u14 14) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2506 113),Z5586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3246,Z6366,Z3246,Z3246⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4451 u112 112),(R Z7758 u64 64),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1557 29),Z5255,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2650,(R Z5699 u112 112),Z2650,Z2650⟩,⟨Z3528,(R Z6524 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z4605 u102 102) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1838,Z5351,Z1838,Z1838⟩,⟨(R u49 Z2895 49),(R Z5816 u102 102),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3774,(R Z6688 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z35,(R Z4180 u14 14),(R Z7241 u28 28),Z35⟩,⟨Z1307,(R Z5103 u14 14),Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R Z5505 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3083,(R Z6134 u71 71),Z3083,Z3083⟩⟩,⟨⟨(R u12 Z515 12),Z4310,(R Z7622 u64 64),(R u12 Z515 12)⟩,⟨(R u29 Z1468 29),Z5194,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R (R Z5613 u100 100) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z6410,Z3317,Z3317⟩⟩,⟨⟨Z908,Z4502,Z908,Z908⟩,⟨(R u93 Z1595 93),(R Z5276 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2713 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3589,Z6560,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,(R Z5380 u100 100),Z2083,Z2083⟩,⟨(R Z2972 u42 42),(R Z5871 u120 120),(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z3847,(R (R Z6768 u28 28) u68 68),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4203,(R (R Z7342 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1356,(R Z5124 u14 14),Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R Z5528 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,(R Z6192 u28 28),Z3099,Z3099⟩⟩,⟨⟨Z558,Z4358,(R Z7667 u88 88),Z558⟩,⟨(R u93 Z1490 93),Z5216,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2556 113),(R Z5645 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R (R Z6451 u28 28) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z941,(R Z4534 u112 112),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5307 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2781 u102 102) u120 120),Z5751,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3637,Z6596,Z3637,Z3637⟩⟩,⟨⟨Z1128,(R Z4716 u120 120),Z1128,Z1128⟩,⟨(R u106 Z2182 106),(R Z5413 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2992 106),(R Z5990 u68 68),(R u106 Z2992 106),(R u106 Z2992 106)⟩,⟨Z3876,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4233 u112 112),(R Z7502 u88 88),(R Z164 u8 8)⟩,⟨Z1390,(R (R Z5144 u14 14) u120 120),Z1390,Z1390⟩,⟨(R u109 Z2420 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,(R Z6251 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4400,(R Z7698 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5234,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),(R Z5666 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z6486 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z984,(R (R Z4570 u100 100) u112 112),Z984,Z984⟩,⟨(R Z1787 u39 39),Z5328,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2829 103),(R Z5786 u100 100),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3729,Z6654,Z3729,Z3729⟩⟩,⟨⟨Z1161,(R (R Z5063 u14 14) u100 100),Z1161,Z1161⟩,⟨Z2219,Z5440,Z2219,Z2219⟩,⟨Z3028,(R (R Z6026 u64 64) u68 68),Z3028,Z3028⟩,⟨(R Z4124 u14 14),(R (R Z6880 u64 64) u68 68),(R Z4124 u14 14),(R Z4124 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4156 u14 14) u102 102),(R (R Z7157 u64 64) u71 71),(R u65 Z19 65)⟩,⟨Z1219,(R Z5089 u14 14),Z1219,Z1219⟩,⟨(R u12 Z2261 12),(R (R Z5477 u102 102) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3052,(R Z6094 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z462 12),Z4266,(R Z7571 u88 88),(R u12 Z462 12)⟩,⟨Z1444,(R Z5182 u14 14),Z1444,Z1444⟩,⟨(R u113 Z2510 113),(R Z5593 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3261,Z6380,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4462,(R Z7781 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5259 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2654,(R Z5704 u120 120),Z2654,Z2654⟩,⟨Z3540,(R (R Z6532 u28 28) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z1030,(R Z4611 u102 102),Z1030,Z1030⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5359 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2934 113),(R Z5856 u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3799,(R Z6700 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4186 u14 14),(R Z7309 u28 28),(R u1 Z39 1)⟩,⟨(R Z1328 u28 28),(R Z5109 u14 14),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2315 109),Z5510,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,(R Z6150 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R u12 Z519 12),Z4322,(R Z7629 u64 64),(R u12 Z519 12)⟩,⟨(R u29 Z1472 29),(R Z5199 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2528 49),(R (R Z5620 u102 102) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,Z6424,Z3321,Z3321⟩⟩,⟨⟨Z923,Z4510,Z923,Z923⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5282 u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2734,(R Z5738 u112 112),Z2734,Z2734⟩,⟨Z3596,(R Z6568 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4696 u112 112) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5386 u102 102) u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2978 106),(R (R Z5958 u68 68) u71 71),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3855,(R (R Z6806 u68 68) u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4209,(R Z7348 u28 28),(R u1 Z100 1)⟩,⟨Z1360,(R (R Z5128 u14 14) u100 100),Z1360,Z1360⟩,⟨(R u45 Z2337 45),(R Z5532 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6208,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4368,(R Z7678 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z5220,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),(R Z5649 u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z6458 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z960,(R Z4540 u120 120),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2785 u102 102),(R (R Z5758 u100 100) u102 102),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3644,Z6630,Z3644,Z3644⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4723,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u106 Z2186 106),Z5420,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3003,(R Z6002 u68 68),Z3003,Z3003⟩,⟨Z3880,(R Z6846 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z257,(R Z4238 u120 120),(R Z7507 u88 88),Z257⟩,⟨Z1395,(R (R (R Z5148 u14 14) u100 100) u102 102),Z1395,Z1395⟩,⟨(R u109 Z2424 109),(R Z5572 u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3206,Z6268,Z3206,Z3206⟩⟩,⟨⟨(R Z722 u70 70),(R Z4408 u120 120),(R (R Z7722 u28 28) u64 64),(R Z722 u70 70)⟩,⟨(R u93 Z1530 93),Z5241,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2614 113),(R Z5670 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z6494 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z989,(R Z4578 u100 100),Z989,Z989⟩,⟨(R u103 Z1808 103),(R Z5335 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2833 103),(R (R Z5803 u102 102) u120 120),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3758,Z6662,Z3758,Z3758⟩⟩,⟨⟨Z1187,(R (R Z5069 u14 14) u120 120),Z1187,Z1187⟩,⟨Z2224,Z5448,Z2224,Z2224⟩,⟨Z3032,(R Z6038 u70 70),Z3032,Z3032⟩,⟨(R Z4132 u14 14),(R (R Z6959 u70 70) u88 88),(R Z4132 u14 14),(R Z4132 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4169 u14 14) u112 112),(R (R Z7172 u64 64) u71 71),(R u65 Z23 65)⟩,⟨Z1254,(R (R Z5093 u14 14) u102 102),Z1254,Z1254⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5495 u120 120),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3073 u64 64),(R Z6106 u71 71),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4290,(R (R Z7577 u64 64) u88 88),(R u106 Z495 106)⟩,⟨Z1452,(R (R Z5186 u14 14) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2514 113),Z5597,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3297,Z6394,Z3297,Z3297⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4471,Z7825,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5265,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2676 u120 120),(R Z5711 u100 100),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3550,Z6544,Z3550,Z3550⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4619 u102 102),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1948 u40 40),Z5367,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2953,Z5861,Z2953,Z2953⟩,⟨Z3818,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,Z7330,(R u1 Z44 1)⟩,⟨Z1341,(R Z5113 u14 14),Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R Z5517 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3091,(R Z6158 u71 71),Z3091,Z3091⟩⟩,⟨⟨Z525,(R Z4334 u102 102),(R (R Z7637 u28 28) u88 88),Z525⟩,⟨(R u29 Z1477 29),Z5206,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2532 49),(R Z5624 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,Z6432,Z3331,Z3331⟩⟩,⟨⟨Z928,(R Z4518 u102 102),Z928,Z928⟩,⟨(R u80 Z1638 80),(R Z5299 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2748,Z5742,Z2748,Z2748⟩,⟨Z3616,Z6580,Z3616,Z3616⟩⟩,⟨⟨Z1107,(R Z4703 u112 112),Z1107,Z1107⟩,⟨(R u106 Z2166 106),(R Z5404 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2984 106),(R Z5968 u68 68),(R u106 Z2984 106),(R u106 Z2984 106)⟩,⟨Z3861,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4213 u100 100),Z7378,(R u1 Z104 1)⟩,⟨Z1380,(R (R Z5134 u14 14) u120 120),Z1380,Z1380⟩,⟨Z2382,(R Z5538 u120 120),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6218,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4377,(R Z7683 u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),Z5224,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2586 49),(R Z5653 u100 100),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3386,(R Z6470 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z969,Z4547,Z969,Z969⟩,⟨Z1725,Z5316,Z1725,Z1725⟩,⟨Z2791,(R Z5776 u100 100),Z2791,Z2791⟩,⟨Z3672,Z6638,Z3672,Z3672⟩⟩,⟨⟨Z1148,Z4731,Z1148,Z1148⟩,⟨Z2197,(R Z5427 u120 120),Z2197,Z2197⟩,⟨Z3011,(R Z6010 u68 68),Z3011,Z3011⟩,⟨Z3884,(R Z6851 u68 68),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z314,Z4243,(R Z7515 u28 28),Z314⟩,⟨Z1403,(R (R Z5155 u14 14) u100 100),Z1403,Z1403⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5576,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3211,Z6278,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4418,(R (R Z7729 u28 28) u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5245,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2626,(R (R Z5676 u102 102) u120 120),Z2626,Z2626⟩,⟨Z3495,(R Z6506 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z995,(R Z4584 u100 100),Z995,Z995⟩,⟨Z1821,Z5340,Z1821,Z1821⟩,⟨Z2847,(R (R (R Z5807 u102 102) u112 112) u120 120),Z2847,Z2847⟩,⟨Z3762,(R Z6670 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5073 u14 14),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2237,Z5452,Z2237,Z2237⟩,⟨Z3037,(R (R Z6058 u28 28) u70 70),Z3037,Z3037⟩,⟨(R Z4137 u14 14),(R Z7029 u70 70),(R Z4137 u14 14),(R Z4137 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4174 u14 14) u120 120),(R Z7215 u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1286 93),(R Z5099 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),(R (R Z5499 u112 112) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6126 u28 28) u71 71),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4298 u120 120),(R (R Z7587 u28 28) u64 64),(R u106 Z505 106)⟩,⟨(R Z1462 u76 76),(R Z5190 u14 14),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2518 113),(R Z5604 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3313 u112 112),(R Z6402 u88 88),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z897,(R Z4494 u112 112),Z7844,Z897⟩,⟨(R u93 Z1591 93),(R (R Z5272 u100 100) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z5715 u100 100),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3572,Z6552,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4676 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5376 u100 100),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2967 u42 42),(R Z5867 u112 112),(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨Z3827,(R (R Z6744 u68 68) u71 71),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R Z7337 u88 88),(R u65 Z71 65)⟩,⟨Z1350,(R (R Z5118 u14 14) u102 102),Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z5521,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3095,Z6170,Z3095,Z3095⟩⟩,⟨⟨Z554,(R Z4351 u112 112),(R (R Z7641 u28 28) u88 88),Z554⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z5641,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,Z6444,Z3341,Z3341⟩⟩,⟨⟨Z932,Z4530,Z932,Z932⟩,⟨(R u80 Z1648 80),(R (R Z5303 u112 112) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2754,(R Z5746 u112 112),Z2754,Z2754⟩,⟨Z3620,Z6588,Z3620,Z3620⟩⟩,⟨⟨Z1117,(R Z4708 u112 112),Z1117,Z1117⟩,⟨(R u106 Z2175 106),(R Z5409 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2988 106),(R (R Z5982 u68 68) u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩,⟨Z3868,(R (R Z6830 u28 28) u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4220 u102 102),(R Z7489 u88 88),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1384 u28 28),(R (R Z5138 u14 14) u100 100),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2394 45),(R (R Z5546 u100 100) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3179 u64 64),(R Z6245 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4382 u100 100),(R (R Z7687 u64 64) u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),(R Z5230 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),(R Z5659 u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3434,(R Z6478 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z979,Z4552,Z979,Z979⟩,⟨(R u106 Z1758 106),(R Z5322 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2802,(R (R Z5782 u100 100) u112 112),Z2802,Z2802⟩,⟨Z3718,Z6648,Z3718,Z3718⟩⟩,⟨⟨Z1154,(R Z5059 u14 14),Z1154,Z1154⟩,⟨Z2211,(R Z5434 u102 102),Z2211,Z2211⟩,⟨Z3018,(R Z6018 u68 68),Z3018,Z3018⟩,⟨(R Z3958 u120 120),(R (R Z6868 u64 64) u68 68),(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩,⟨⟨⟨Z406,Z4250,(R Z7520 u28 28),Z406⟩,⟨Z1408,(R (R (R Z5161 u14 14) u102 102) u120 120),Z1408,Z1408⟩,⟨(R u49 Z2492 49),(R Z5580 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3235 u64 64),(R Z6356 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4432 u100 100),Z7735,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1553,(R Z5249 u102 102),Z1553,Z1553⟩,⟨Z2646,(R Z5693 u112 112),Z2646,Z2646⟩,⟨Z3505,(R Z6514 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z1002,(R Z4600 u102 102),Z1002,Z1002⟩,⟨Z1828,(R Z5347 u112 112),Z1828,Z1828⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z5811 u102 102) u120 120),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3767,Z6676,Z3767,Z3767⟩⟩,⟨⟨Z1203,(R (R Z5079 u14 14) u102 102),Z1203,Z1203⟩,⟨Z2241,(R Z5459 u112 112),Z2241,Z2241⟩,⟨Z3044,(R Z6068 u70 70),Z3044,Z3044⟩,⟨(R Z4144 u14 14),(R (R Z7095 u71 71) u88 88),(R Z4144 u14 14),(R Z4144 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4152 u14 14) u100 100),(R (R Z7123 u28 28) u71 71),(R u1 Z10 1)⟩,⟨Z1212,(R Z5086 u14 14),Z1212,Z1212⟩,⟨(R u12 Z2251 12),(R Z5471 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3049,(R Z6086 u70 70),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R Z7560 u64 64),(R u65 Z446 65)⟩,⟨Z1440,(R (R Z5179 u14 14) u120 120),Z1440,Z1440⟩,⟨(R u113 Z2507 113),Z5587,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,Z6368,Z3258,Z3258⟩⟩,⟨⟨Z830,(R Z4452 u112 112),Z7761,Z830⟩,⟨(R u29 Z1564 29),Z5256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2651,(R Z5700 u112 112),Z2651,Z2651⟩,⟨Z3531,(R Z6525 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z1017,(R (R Z4606 u102 102) u120 120),Z1017,Z1017⟩,⟨Z1871,Z5352,Z1871,Z1871⟩,⟨(R u49 Z2907 49),(R (R Z5853 u112 112) u120 120),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3793,Z6690,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4182 u14 14),(R (R Z7247 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1315,(R Z5104 u14 14),Z1315,Z1315⟩,⟨(R u45 Z2312 45),Z5507,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3084,(R Z6142 u71 71),Z3084,Z3084⟩⟩,⟨⟨(R u12 Z516 12),Z4314,Z7623,(R u12 Z516 12)⟩,⟨(R u29 Z1469 29),Z5195,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2524 49),(R Z5614 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z6412,Z3318,Z3318⟩⟩,⟨⟨Z920,Z4503,Z920,Z920⟩,⟨Z1606,(R Z5279 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2714 113),(R Z5722 u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3591,Z6562,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2107 u42 42),(R Z5381 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2973,Z5872,Z2973,Z2973⟩,⟨Z3848,(R (R Z6794 u68 68) u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4204,(R Z7344 u28 28),(R u1 Z91 1)⟩,⟨Z1357,(R Z5125 u14 14),Z1357,Z1357⟩,⟨Z2329,Z5529,Z2329,Z2329⟩,⟨Z3100,Z6194,Z3100,Z3100⟩⟩,⟨⟨(R Z559 u76 76),Z4362,(R Z7669 u88 88),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5217 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),(R Z5646 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,(R (R Z6452 u28 28) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z944,(R Z4535 u112 112),Z944,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5308 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2782 u120 120),Z5752,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3639,(R Z6598 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1139,(R Z4718 u120 120),Z1139,Z1139⟩,⟨(R u106 Z2183 106),(R Z5414 u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2994,(R Z5992 u68 68),Z2994,Z2994⟩,⟨Z3877,(R Z6839 u68 68),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4234 u112 112),(R Z7503 u88 88),(R u1 Z195 1)⟩,⟨Z1392,(R Z5145 u14 14),Z1392,Z1392⟩,⟨(R u109 Z2421 109),(R Z5556 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,(R Z6252 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4402 u112 112),(R (R Z7704 u28 28) u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5235,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z6488 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z985,(R (R Z4571 u100 100) u112 112),Z985,Z985⟩,⟨(R Z1788 u39 39),Z5329,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2830 103),(R Z5787 u100 100),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3733,Z6656,Z3733,Z3733⟩⟩,⟨⟨Z1167,(R (R Z5064 u14 14) u102 102),Z1167,Z1167⟩,⟨Z2220,Z5441,Z2220,Z2220⟩,⟨Z3029,(R (R Z6028 u64 64) u68 68),Z3029,Z3029⟩,⟨(R Z4126 u14 14),(R (R Z6947 u70 70) u88 88),(R Z4126 u14 14),(R Z4126 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4166 u14 14),(R Z7165 u71 71),(R u65 Z20 65)⟩,⟨(R Z1222 u8 8),(R Z5090 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u12 Z2262 12),(R Z5478 u102 102),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3054,(R (R Z6098 u64 64) u70 70),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z473 12),Z4270,(R Z7572 u88 88),(R u12 Z473 12)⟩,⟨Z1446,(R (R (R Z5183 u14 14) u112 112) u120 120),Z1446,Z1446⟩,⟨(R u113 Z2511 113),(R Z5594 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,Z6382,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4463,(R Z7786 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5262,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2663,Z5705,Z2663,Z2663⟩,⟨Z3545,Z6534,Z3545,Z3545⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z4615 u102 102),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u109 Z1917 109),Z5361,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2942,(R Z5857 u120 120),Z2942,Z2942⟩,⟨Z3800,(R Z6708 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4187 u14 14),Z7318,(R u1 Z41 1)⟩,⟨(R Z1329 u28 28),(R (R Z5110 u14 14) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2316 109),(R Z5512 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3088,(R Z6152 u71 71),Z3088,Z3088⟩⟩,⟨⟨(R u12 Z521 12),Z4326,Z7630,(R u12 Z521 12)⟩,⟨(R u29 Z1473 29),(R Z5203 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2529 49),(R (R Z5621 u102 102) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z6426,Z3325,Z3325⟩⟩,⟨⟨Z924,(R Z4514 u100 100),Z924,Z924⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5283 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2737,(R Z5739 u120 120),Z2737,Z2737⟩,⟨Z3613,Z6574,Z3613,Z3613⟩⟩,⟨⟨Z1091,(R Z4698 u112 112),Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R Z5387 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R (R Z5960 u68 68) u71 71),Z2979,Z2979⟩,⟨Z3856,(R (R Z6807 u28 28) u68 68),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4210,(R Z7350 u28 28),(R u1 Z101 1)⟩,⟨Z1375,(R (R Z5129 u14 14) u102 102),Z1375,Z1375⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5533 u102 102),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6210,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),Z4370,(R Z7680 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z5221,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2577 49),Z5650,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R Z6460 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z962,Z4542,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z5760 u100 100) u102 102),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3645,Z6632,Z3645,Z3645⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z4726,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u106 Z2187 106),(R Z5422 u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3005,(R Z6004 u68 68),Z3005,Z3005⟩,⟨Z3881,(R (R Z6847 u64 64) u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z266,(R Z4239 u120 120),(R Z7508 u88 88),Z266⟩,⟨Z1396,(R (R (R Z5152 u14 14) u100 100) u112 112),Z1396,Z1396⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5573 u120 120),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3207,Z6270,Z3207,Z3207⟩⟩,⟨⟨Z724,Z4410,(R Z7724 u28 28),Z724⟩,⟨(R u93 Z1531 93),(R Z5242 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R Z5671 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R Z6496 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z990,(R Z4579 u100 100),Z990,Z990⟩,⟨(R u103 Z1809 103),(R Z5336 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2835 u120 120),(R Z5804 u102 102),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3759,Z6664,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z5070 u14 14),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2225,(R Z5449 u112 112),Z2225,Z2225⟩,⟨Z3033,(R Z6046 u70 70),Z3033,Z3033⟩,⟨(R Z4134 u14 14),(R (R Z6979 u70 70) u88 88),(R Z4134 u14 14),(R Z4134 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4170 u14 14) u112 112),(R Z7176 u88 88),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R Z5096 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),Z5496,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6114 u71 71),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z502,Z4292,(R Z7581 u28 28),Z502⟩,⟨Z1454,(R (R Z5187 u14 14) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2515 113),(R Z5599 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3303,(R Z6398 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R Z7829 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5266,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z5712 u100 100) u112 112),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3563,Z6546,Z3563,Z3563⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z4620 u102 102),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5368 u112 112),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2959,(R (R Z5863 u112 112) u120 120),Z2959,Z2959⟩,⟨Z3823,(R (R Z6734 u68 68) u71 71),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4195,(R Z7331 u64 64),(R u1 Z45 1)⟩,⟨Z1347,(R Z5114 u14 14),Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z5518,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3092,(R Z6160 u71 71),Z3092,Z3092⟩⟩,⟨⟨Z531,(R Z4335 u102 102),(R (R Z7638 u28 28) u88 88),Z531⟩,⟨(R u29 Z1483 29),Z5207,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2549 113),(R Z5638 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,Z6434,Z3333,Z3333⟩⟩,⟨⟨Z929,(R Z4519 u102 102),Z929,Z929⟩,⟨Z1639,Z5300,Z1639,Z1639⟩,⟨Z2749,(R (R Z5743 u112 112) u120 120),Z2749,Z2749⟩,⟨Z3617,Z6582,Z3617,Z3617⟩⟩,⟨⟨Z1108,(R Z4704 u112 112),Z1108,Z1108⟩,⟨(R u106 Z2172 106),Z5405,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2985,(R Z5974 u68 68),Z2985,Z2985⟩,⟨Z3863,(R (R Z6822 u68 68) u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4215 u100 100),(R Z7382 u64 64),(R u65 Z128 65)⟩,⟨(R Z1381 u28 28),(R Z5135 u14 14),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2383 45),Z5539,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6232 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4378,(R (R Z7684 u64 64) u88 88),(R u12 Z574 12)⟩,⟨(R u93 Z1499 93),(R Z5225 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2587 49),(R Z5654 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3388,(R Z6472 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z970,Z4548,Z970,Z970⟩,⟨Z1735,(R Z5317 u100 100),Z1735,Z1735⟩,⟨Z2792,(R (R (R Z5779 u100 100) u112 112) u120 120),Z2792,Z2792⟩,⟨Z3677,Z6640,Z3677,Z3677⟩⟩,⟨⟨Z1149,Z4732,Z1149,Z1149⟩,⟨Z2198,Z5430,Z2198,Z2198⟩,⟨Z3012,(R Z6012 u68 68),Z3012,Z3012⟩,⟨Z3885,(R (R Z6855 u64 64) u68 68),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4246,(R Z7516 u28 28),(R Z321 u8 8)⟩,⟨Z1404,(R (R Z5156 u14 14) u100 100),Z1404,Z1404⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5577 u112 112) u120 120),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3232 u64 64),(R Z6292 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,Z4420,(R (R Z7731 u28 28) u64 64),Z750⟩,⟨(R u93 Z1535 93),Z5246,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2628,(R Z5677 u102 102),Z2628,Z2628⟩,⟨Z3498,(R Z6508 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z996,(R Z4586 u100 100),Z996,Z996⟩,⟨Z1822,Z5341,Z1822,Z1822⟩,⟨Z2853,(R (R Z5808 u102 102) u112 112),Z2853,Z2853⟩,⟨Z3763,(R Z6672 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5074 u14 14),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2238,Z5453,Z2238,Z2238⟩,⟨Z3038,(R (R Z6060 u28 28) u70 70),Z3038,Z3038⟩,⟨(R Z4140 u14 14),(R (R Z7067 u64 64) u71 71),(R Z4140 u14 14),(R Z4140 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4175 u14 14) u120 120),(R (R Z7227 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R Z5100 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R Z5500 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3079,(R (R Z6128 u28 28) u71 71),Z3079,Z3079⟩⟩,⟨⟨(R Z506 u76 76),(R Z4300 u120 120),Z7612,(R Z506 u76 76)⟩,⟨(R Z1463 u76 76),(R Z5191 u14 14),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2519 113),Z5605,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z6404 u88 88),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z900,(R Z4495 u112 112),(R Z7845 u64 64),Z900⟩,⟨(R u93 Z1592 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2682 49),(R Z5716 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3574,Z6554,Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4680 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5377 u100 100) u112 112),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2969 u42 42),(R Z5868 u112 112),(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z3829,(R (R Z6752 u68 68) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4200,(R Z7338 u88 88),(R (R Z87 u68 68) u70 70)⟩,⟨Z1353,(R Z5121 u14 14),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z5522 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3096,Z6178,Z3096,Z3096⟩⟩,⟨⟨Z555,(R Z4352 u112 112),(R (R (R Z7642 u28 28) u64 64) u88 88),Z555⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2553 113),Z5642,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R Z6446 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z933,Z4531,Z933,Z933⟩,⟨(R u80 Z1651 80),(R Z5304 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2757,(R Z5747 u120 120),Z2757,Z2757⟩,⟨Z3632,Z6590,Z3632,Z3632⟩⟩,⟨⟨Z1118,(R Z4709 u120 120),Z1118,Z1118⟩,⟨(R u106 Z2176 106),(R Z5410 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2989 106),(R (R Z5984 u68 68) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨Z3873,(R (R Z6832 u28 28) u68 68),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4230,(R Z7490 u28 28),(R u12 Z149 12)⟩,⟨(R Z1385 u28 28),(R (R Z5139 u14 14) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2395 45),(R (R Z5547 u100 100) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3180 u64 64),(R Z6246 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4383 u100 100),(R Z7688 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),(R Z5231 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2591 49),Z5660,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3436,(R Z6480 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z980,(R (R Z4556 u100 100) u102 102),Z980,Z980⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5323 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2810 u39 39),(R (R Z5783 u100 100) u120 120),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3719,(R Z6650 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1155,(R Z5060 u14 14),Z1155,Z1155⟩,⟨Z2212,Z5437,Z2212,Z2212⟩,⟨Z3023,(R Z6020 u68 68),Z3023,Z3023⟩,⟨Z3963,(R (R Z6873 u64 64) u68 68),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4251,(R (R Z7521 u28 28) u64 64),(R u1 Z408 1)⟩,⟨Z1409,(R (R Z5162 u14 14) u102 102),Z1409,Z1409⟩,⟨(R u49 Z2497 49),(R Z5581 u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,(R Z6358 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z806 80),(R Z4435 u102 102),(R Z7740 u64 64),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),Z5252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2647,Z5695,Z2647,Z2647⟩,⟨Z3506,(R Z6516 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z1005,(R (R Z4602 u102 102) u112 112),Z1005,Z1005⟩,⟨Z1832,(R Z5348 u120 120),Z1832,Z1832⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5812 u102 102) u120 120),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3769,Z6678,Z3769,Z3769⟩⟩,⟨⟨Z1205,(R Z5082 u14 14),Z1205,Z1205⟩,⟨Z2242,(R Z5460 u120 120),Z2242,Z2242⟩,⟨Z3045,(R Z6074 u70 70),Z3045,Z3045⟩,⟨(R Z4146 u14 14),(R Z7100 u71 71),(R Z4146 u14 14),(R Z4146 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4154 u14 14) u102 102),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u1 Z13 1)⟩,⟨Z1214,(R Z5087 u14 14),Z1214,Z1214⟩,⟨(R u12 Z2252 12),(R Z5475 u102 102),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3050,(R Z6088 u70 70),Z3050,Z3050⟩⟩,⟨⟨Z455,Z4262,Z7564,Z455⟩,⟨Z1441,(R Z5180 u14 14),Z1441,Z1441⟩,⟨(R u113 Z2508 113),(R Z5589 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3259,Z6374,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4454 u120 120),(R Z7762 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5257,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2652,(R Z5701 u112 112),Z2652,Z2652⟩,⟨Z3536,(R Z6528 u28 28),Z3536,Z3536⟩⟩,⟨⟨Z1019,(R (R Z4607 u102 102) u120 120),Z1019,Z1019⟩,⟨(R u45 Z1879 45),(R Z5353 u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2921 113),(R Z5854 u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3794,Z6692,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4183 u14 14),Z7285,(R u1 Z37 1)⟩,⟨Z1316,(R (R Z5105 u14 14) u100 100),Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z5508,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3085,(R Z6146 u71 71),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z517 12),Z4316,Z7625,(R u12 Z517 12)⟩,⟨(R u29 Z1470 29),Z5196,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2525 49),(R Z5615 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,Z6414,Z3319,Z3319⟩⟩,⟨⟨Z921,Z4506,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5280 u102 102) u112 112),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2720 113),(R Z5723 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3593,Z6564,Z3593,Z3593⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4694 u112 112) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5384 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2975 106),(R (R Z5954 u68 68) u70 70),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3852,(R (R Z6795 u28 28) u68 68),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4206,(R Z7346 u28 28),(R u1 Z92 1)⟩,⟨Z1358,(R Z5126 u14 14),Z1358,Z1358⟩,⟨(R u45 Z2331 45),Z5530,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,Z6198,Z3102,Z3102⟩⟩,⟨⟨(R Z560 u76 76),Z4364,(R (R Z7672 u64 64) u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5218 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2558 113),(R Z5647 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R Z6454 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z957,(R Z4536 u112 112),Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z5755 u100 100) u102 102),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3641,(R Z6599 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R Z4720 u120 120),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u106 Z2184 106),Z5418,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2999,(R Z5994 u68 68),Z2999,Z2999⟩,⟨Z3878,(R Z6841 u68 68),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4235 u112 112),(R Z7505 u88 88),(R u65 Z239 65)⟩,⟨Z1393,(R Z5146 u14 14),Z1393,Z1393⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5557 u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3198,Z6254,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4404 u112 112),(R (R Z7717 u28 28) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5236,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),(R (R Z5668 u100 100) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R (R Z6490 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z986,(R (R Z4574 u100 100) u120 120),Z986,Z986⟩,⟨Z1789,(R Z5330 u100 100),Z1789,Z1789⟩,⟨Z2831,(R Z5788 u100 100),Z2831,Z2831⟩,⟨Z3735,Z6658,Z3735,Z3735⟩⟩,⟨⟨Z1170,(R Z5067 u14 14),Z1170,Z1170⟩,⟨Z2222,Z5443,Z2222,Z2222⟩,⟨Z3030,(R (R Z6030 u70 70) u71 71),Z3030,Z3030⟩,⟨(R Z4130 u14 14),(R Z6956 u70 70),(R Z4130 u14 14),(R Z4130 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u14 14),(R (R Z7166 u64 64) u71 71),(R u65 Z21 65)⟩,⟨(R Z1224 u8 8),(R Z5091 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2263 u42 42),(R Z5479 u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3060,(R (R Z6100 u64 64) u70 70),Z3060,Z3060⟩⟩,⟨⟨Z491,(R Z4274 u100 100),(R Z7575 u88 88),Z491⟩,⟨Z1448,(R (R Z5184 u14 14) u112 112),Z1448,Z1448⟩,⟨(R u113 Z2512 113),Z5595,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3291,Z6386,Z3291,Z3291⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,Z7789,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5263 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2669,Z5707,Z2669,Z2669⟩,⟨Z3546,Z6536,Z3546,Z3546⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4616 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5362,Z1943,Z1943⟩,⟨Z2946,(R Z5858 u120 120),Z2946,Z2946⟩,⟨Z3801,(R Z6712 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4188 u14 14),(R Z7319 u64 64),(R u1 Z42 1)⟩,⟨(R Z1330 u28 28),(R (R Z5111 u14 14) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2317 109),Z5515,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,(R Z6154 u71 71),Z3089,Z3089⟩⟩,⟨⟨(R u12 Z522 12),Z4328,(R (R Z7634 u28 28) u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),(R Z5204 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2530 49),(R Z5622 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z6428,Z3326,Z3326⟩⟩,⟨⟨Z926,(R Z4515 u100 100),Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5284 u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2742,Z5740,Z2742,Z2742⟩,⟨Z3614,Z6576,Z3614,Z3614⟩⟩,⟨⟨Z1095,(R Z4699 u112 112),Z1095,Z1095⟩,⟨(R u106 Z2164 106),(R Z5388 u102 102),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2982 106),(R Z5962 u68 68),(R u106 Z2982 106),(R u106 Z2982 106)⟩,⟨Z3858,(R Z6811 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4211,(R Z7351 u28 28),(R u1 Z102 1)⟩,⟨Z1376,(R Z5132 u14 14),Z1376,Z1376⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5536,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6212,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z564,Z4374,(R (R Z7681 u64 64) u88 88),Z564⟩,⟨(R u93 Z1496 93),Z5222,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2578 49),Z5651,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z6466 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z967,Z4543,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5313,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R (R Z5774 u100 100) u112 112),Z2787,Z2787⟩,⟨Z3649,Z6634,Z3649,Z3649⟩⟩,⟨⟨(R Z1146 u70 70),Z4727,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u106 Z2188 106),Z5425,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3006,(R Z6006 u68 68),Z3006,Z3006⟩,⟨Z3882,(R Z6849 u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4240 u120 120),(R Z7509 u88 88),(R (R Z268 u8 8) u14 14)⟩,⟨Z1400,(R (R (R Z5153 u14 14) u100 100) u120 120),Z1400,Z1400⟩,⟨(R (R Z2457 u16 16) u40 40),Z5574,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3208,Z6272,Z3208,Z3208⟩⟩,⟨⟨(R Z745 u16 16),Z4414,(R Z7725 u28 28),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5243 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),(R Z5674 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3491,(R Z6498 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z992,(R Z4580 u100 100),Z992,Z992⟩,⟨(R Z1815 u100 100),Z5338,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2841,(R Z5805 u102 102),Z2841,Z2841⟩,⟨Z3760,Z6666,Z3760,Z3760⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5071 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,(R Z5450 u120 120),Z2235,Z2235⟩,⟨Z3034,(R Z6050 u70 70),Z3034,Z3034⟩,⟨(R Z4135 u14 14),(R (R (R Z6991 u28 28) u64 64) u70 70),(R Z4135 u14 14),(R Z4135 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4171 u14 14) u112 112),(R Z7177 u28 28),(R u65 Z26 65)⟩,⟨(R u29 Z1261 29),(R (R Z5097 u14 14) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2298 45),Z5497,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6118 u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4294 u112 112),(R Z7582 u28 28),(R u106 Z503 106)⟩,⟨Z1457,(R (R Z5188 u14 14) u120 120),Z1457,Z1457⟩,⟨(R u113 Z2516 113),Z5602,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6400 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z883,Z4490,Z7835,Z883⟩,⟨(R u93 Z1583 93),Z5267,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2678 u100 100),(R (R Z5713 u100 100) u120 120),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3564,Z6548,Z3564,Z3564⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z4674 u112 112),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5370,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2961,(R (R Z5864 u112 112) u120 120),Z2961,Z2961⟩,⟨Z3825,(R (R Z6735 u68 68) u71 71),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4196,(R (R Z7332 u28 28) u88 88),(R u65 Z69 65)⟩,⟨Z1348,(R Z5115 u14 14),Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z5519,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,(R Z6162 u71 71),Z3093,Z3093⟩⟩,⟨⟨Z550,(R Z4336 u102 102),(R (R Z7639 u28 28) u88 88),Z550⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),(R Z5639 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,Z6436,Z3335,Z3335⟩⟩,⟨⟨Z930,(R Z4520 u102 102),Z930,Z930⟩,⟨(R u80 Z1642 80),Z5301,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2750,(R Z5744 u112 112),Z2750,Z2750⟩,⟨Z3618,Z6584,Z3618,Z3618⟩⟩,⟨⟨Z1111,(R Z4706 u112 112),Z1111,Z1111⟩,⟨(R u106 Z2173 106),Z5406,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2986 106),(R Z5978 u68 68),(R u106 Z2986 106),(R u106 Z2986 106)⟩,⟨Z3864,(R (R Z6823 u68 68) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4216 u100 100),Z7390,(R u65 Z129 65)⟩,⟨(R Z1382 u28 28),(R Z5136 u14 14),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2385 45),Z5540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3158,Z6238,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z580 12),Z4380,(R Z7685 u88 88),(R u12 Z580 12)⟩,⟨Z1500,(R Z5226 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2588 49),Z5657,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3390,(R Z6474 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z971,Z4550,Z971,Z971⟩,⟨(R Z1736 u42 42),(R Z5318 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2794,(R (R Z5780 u100 100) u112 112),Z2794,Z2794⟩,⟨Z3706,Z6644,Z3706,Z3706⟩⟩,⟨⟨Z1151,(R Z5057 u14 14),Z1151,Z1151⟩,⟨Z2199,Z5431,Z2199,Z2199⟩,⟨Z3016,(R Z6014 u68 68),Z3016,Z3016⟩,⟨Z3886,(R Z6863 u68 68),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4247,(R Z7517 u28 28),(R (R Z322 u8 8) u39 39)⟩,⟨Z1406,(R (R Z5159 u14 14) u102 102),Z1406,Z1406⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5578 u112 112),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3233 u64 64),Z6350,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4422,(R (R Z7732 u28 28) u64 64),(R u80 Z756 80)⟩,⟨(R u93 Z1536 93),Z5247,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2641,(R Z5678 u102 102),Z2641,Z2641⟩,⟨Z3500,(R Z6510 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z999,(R Z4588 u100 100),Z999,Z999⟩,⟨Z1826,(R Z5342 u100 100),Z1826,Z1826⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z5809 u102 102) u112 112),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3764,Z6673,Z3764,Z3764⟩⟩,⟨⟨(R Z1200 u71 71),(R Z5075 u14 14),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2239,(R Z5455 u102 102),Z2239,Z2239⟩,⟨Z3042,(R Z6062 u70 70),Z3042,Z3042⟩,⟨(R Z4142 u14 14),(R (R Z7083 u71 71) u88 88),(R Z4142 u14 14),(R Z4142 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u14 14) u120 120),(R Z7231 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1293 93),(R Z5101 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2304 45),(R Z5501 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R Z6130 u71 71),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4302,Z7614,Z512⟩,⟨(R Z1464 u76 76),(R Z5192 u14 14),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2521 113),Z5607,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z6406 u28 28),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z906,(R Z4496 u112 112),Z7846,Z906⟩,⟨(R u93 Z1593 93),(R Z5274 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2705,(R Z5719 u102 102),Z2705,Z2705⟩,⟨Z3575,Z6556,Z3575,Z3575⟩⟩,⟨⟨(R u29 Z1051 29),Z4687,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2015 103),(R (R Z5378 u100 100) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2970 u42 42),(R Z5869 u120 120),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3830,(R (R Z6753 u28 28) u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,Z4201,(R Z7340 u88 88),Z88⟩,⟨Z1354,(R (R Z5122 u14 14) u112 112),Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z5526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3097,(R Z6186 u88 88),Z3097,Z3097⟩⟩,⟨⟨Z556,(R Z4354 u120 120),(R (R Z7651 u64 64) u88 88),Z556⟩,⟨(R u93 Z1488 93),(R Z5212 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2554 113),(R (R Z5643 u112 112) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R Z6448 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z934,Z4532,Z934,Z934⟩,⟨(R Z1654 u88 88),(R Z5305 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2769,(R Z5748 u120 120),Z2769,Z2769⟩,⟨Z3633,Z6592,Z3633,Z3633⟩⟩,⟨⟨Z1119,(R Z4710 u120 120),Z1119,Z1119⟩,⟨(R u106 Z2177 106),(R Z5411 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2990,(R (R Z5986 u28 28) u68 68),Z2990,Z2990⟩,⟨Z3874,(R (R Z6833 u28 28) u68 68),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4231,(R Z7500 u64 64),(R u12 Z150 12)⟩,⟨Z1386,(R Z5142 u14 14),Z1386,Z1386⟩,⟨(R u45 Z2398 45),(R Z5548 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3181 u64 64),(R Z6247 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4387 u102 102),(R Z7690 u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5232,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),Z5661,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z6482 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z981,(R Z4567 u100 100),Z981,Z981⟩,⟨Z1765,Z5325,Z1765,Z1765⟩,⟨(R u103 Z2827 103),(R (R Z5784 u100 100) u120 120),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3722,(R Z6651 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1158,(R Z5061 u14 14),Z1158,Z1158⟩,⟨Z2214,(R Z5438 u112 112),Z2214,Z2214⟩,⟨Z3025,(R Z6022 u68 68),Z3025,Z3025⟩,⟨(R Z4122 u14 14),(R Z6876 u68 68),(R Z4122 u14 14),(R Z4122 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4252,(R Z7551 u64 64),(R u1 Z421 1)⟩,⟨Z1410,(R (R Z5163 u14 14) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2498 49),Z5584,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3242,(R Z6360 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4445,Z7748,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5253 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2648,Z5696,Z2648,Z2648⟩,⟨Z3512,(R Z6518 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z1008,(R (R Z4603 u102 102) u112 112),Z1008,Z1008⟩,⟨Z1833,Z5349,Z1833,Z1833⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z5814 u102 102),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3771,Z6682,Z3771,Z3771⟩⟩,⟨⟨Z1206,(R (R Z5083 u14 14) u112 112),Z1206,Z1206⟩,⟨Z2247,Z5463,Z2247,Z2247⟩,⟨Z3046,(R Z6078 u70 70),Z3046,Z3046⟩,⟨(R Z4147 u14 14),(R (R Z7106 u64 64) u71 71),(R Z4147 u14 14),(R Z4147 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36295 ok36295)
