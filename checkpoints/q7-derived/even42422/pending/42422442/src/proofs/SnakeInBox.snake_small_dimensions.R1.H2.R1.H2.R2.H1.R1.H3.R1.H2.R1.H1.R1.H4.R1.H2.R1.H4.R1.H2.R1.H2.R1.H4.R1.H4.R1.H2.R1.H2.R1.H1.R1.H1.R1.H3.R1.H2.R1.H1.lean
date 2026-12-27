import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35714 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473693) (lf 9445831945212029468728) (lf 155653)) (node (lf 95119232770189) (lf 9371729702649489375262) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 90170355646496) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 8707908114877520871436) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1062950677531951160) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1062930883167911956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838921751) (lf 94568469331996) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 9372081013107238862932) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 9076843001849941131286) (lf 7986913395) (lf 7986913395))) (node (node (lf 2214846493) (lf 131954818023496) (lf 2214846493) (lf 2214846493)) (node (lf 17114325167) (lf 85221680873486) (lf 17114325167) (lf 17114325167)) (node (lf 778271) (lf 8781397851398063046664) (lf 778271) (lf 778271)) (node (lf 9445872513900345131196) (lf 8781478931584518651940) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 9445831951809099235396) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 112160789856286) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630859) (lf 138005219033120) (lf 630859) (lf 630859)) (node (lf 9076870068535266164902) (lf 882783596853854222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 139650057355316) (lf 31339772796967) (lf 31339772796967)) (node (lf 131956429430988) (lf 1153059506470518852) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523735143) (lf 8707754996888236507156) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825393685) (lf 105563719991326) (lf 3825393685) (lf 3825393685)) (node (lf 2056383) (lf 698140414741495816) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 6789068426640514777096) (lf 1007711) (lf 1007711)) (node (lf 13724936101522781667380) (lf 936839987327189024) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 98967590576260) (lf 1835104) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 1130533258372415502) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 8781532959386884407304) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881521099734106302) (lf 8707908128071660404772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9445777915210640457808) (lf 4764803079)) (node (lf 16174669997) (lf 8855247897879028072492) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323595) (lf 1130531060825522212) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9445471634152094990350) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 116561118134336) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879316) (lf 1071971070926241872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1974385) (lf 1153003976569126934) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 1044920334828765192) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 8707538817509052563464) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 1153029265336860704) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1035927981531652230) (lf 95667980976156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 954875284611965060) (lf 1130517865612050452) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 141304359002337) (lf 8707908129171172032550) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 9298113870836938735660) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 1130531060959739942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 8707908115977032499214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 131954818023496) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1071986464089030764) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 9445561710542689075222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 990895282651873428) (lf 138550545711156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1152996279987732488) (lf 15101304989) (lf 15101304989)) (node (lf 1144050110474928310) (lf 1108015258624950304) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15772000427) (lf 9298113862040845713436) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 747682760361295894) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 882782497342226444) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 9076689898154307928120) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 9076689904751377694788) (lf 1138821)) (node (lf 15906218149) (lf 8855256897381701435422) (lf 15906218149) (lf 15906218149)) (node (lf 13490512009) (lf 107762541953056) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 8559955861018387841038) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 1130537659237564472) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 7305649324896429572116) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 131956428636256) (lf 516123) (lf 516123)) (node (lf 15101239497) (lf 9076428662987640897544) (lf 15101239497) (lf 15101239497)) (node (lf 16443662547) (lf 9076870023447705403414) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509830175) (lf 116561923440716) (lf 6509830175) (lf 6509830175)) (node (lf 11806208975238779568160) (lf 1130494775464869902) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101321375) (lf 7305739390291907379208) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 9076734941847163109446) (lf 13221568645)) (node (lf 16040452267) (lf 9298113863140357341214) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1062927584633028622) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2080497675) (lf 3260771) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12470512451469814947858) (lf 1062958374113345606) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192090799) (lf 9445669795834234535956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214764553) (lf 1294366) (lf 2214764553) (lf 2214764553)) (node (lf 1400987) (lf 738675560167014408) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 8559955857719852957704) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 936849882931986464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682631049348) (lf 2064508) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115726917) (lf 1153006726288506894) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 17248821471) (lf 8560181037701221892104) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 9076861023945032040484) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 9445840965605423759440) (lf 2617434119)) (node (lf 131954281660588) (lf 100067101294636) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886871693) (lf 1130537657895387172) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 7674674275065304383502) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 117660629778496) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 1130538760359821392) (lf 14295916693) (lf 14295916693)) (node (lf 70926084202601) (lf 9445471638550141501462) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 18143888187405) (lf 109962840309806) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1071941932593037320) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 9445408580458776805384) (lf 6510321741) (lf 6510321741)) (node (lf 13798700558169410289718) (lf 1071965570347876384) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825524745) (lf 100066027552796) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 1130533258775068692) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 9076861008551869251592) (lf 1990887) (lf 1990887)) (node (lf 141304358772929) (lf 9076861025044543668262) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4899020805) (lf 3539277) (lf 4899020805) (lf 4899020805)) (node (lf 64324987412517) (lf 123156845821996) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436432399) (lf 1130537658029604902) (lf 5436432399) (lf 5436432399)) (node (lf 139104396091627) (lf 9445804900524521013262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 139651399532616) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1130538762238869612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194321) (lf 9445615753738217619478) (lf 16175194321) (lf 16175194321))) (node (node (lf 18144022421519) (lf 116560447045686) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341879) (lf 1130511268005314572) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 7674584199774221926408) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1153056753127964704) (lf 2089211) (lf 2089211))) (node (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1130511268676403222) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1152998479010988044) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 8781587028970692018232) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 8781587035567761784900) (lf 1204363)) (node (lf 103915460010125) (lf 7379562407478526738462) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 127553751547936) (lf 13490495625) (lf 13490495625)) (node (lf 15638257863) (lf 7674521152677973508110) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 3490139) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 1130517868833275972) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 7305739396888977145876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 131951865233436) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 139654083887216) (lf 1564861) (lf 1564861)) (node (lf 15034122440) (lf 6051171642093026263048) (lf 15034122440) (lf 15034122440)) (node (lf 9224480056519836713138) (lf 747687700647411744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 53330676293661) (lf 138552156323916) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705568800) (lf 1130511268139532302) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1144037465621446814) (lf 8781478916191355863048) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634616894) (lf 8781541981979301953572) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 9003056051943247773766) (lf 11074183301)) (node (lf 12819226767) (lf 131951999451166) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162629) (lf 1130511269615927332) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 6125057700878335901710) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 1098987171132375110) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 747680004065984534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261025489326342152) (lf 98967589650476) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 4362575925) (lf 828747552714588168) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 9445399573259522048008) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 1098979471933243424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059360903) (lf 7822131141761518780444) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565911115702276) (lf 738675560972320788) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17248821457) (lf 9445624753240890982408) (lf 17248821457) (lf 17248821457)) (node (lf 70927023743073) (lf 8707691956389057855526) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 9445840978799563292776) (lf 10134560903)) (node (lf 16107700396) (lf 105564659515436) (lf 16107700396) (lf 16107700396)) (node (lf 130306155323533) (lf 828753601303609382) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 9076626824669780443150) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 1130533264412213352) (lf 14832803989) (lf 14832803989)) (node (lf 62129722695761) (lf 9445480645749396258838) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85835946946058649289785356) (lf 131953073193006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 1107970729612066824) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 882780298318970888) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323415) (lf 1062963868517138464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7046897701) (lf 105563585773596) (lf 7046897701) (lf 7046897701)) (node (lf 118210990497927) (lf 1098959681194197012) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 9445840926023005159432) (lf 7315726437) (lf 7315726437)) (node (lf 141303419248833) (lf 8707746009480191049784) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 109960357789828) (lf 3457359) (lf 109960357789828) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 9372080991117006307372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 882806692436803640) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 7674521155976508391444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248530) (lf 3359103) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 138552156323916) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 1153052356893474926) (lf 14967038151) (lf 14967038151)) (node (lf 17248952557) (lf 9445624760937472376854) (lf 17248952557) (lf 17248952557))) (node (node (lf 86441664369572614550798350) (lf 139650191573046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 9002749773083725561864) (lf 6510338135) (lf 6510338135)) (node (lf 70926889558125) (lf 8560036937906308562980) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11068316684945203691532) (lf 6641602572536254922782) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 1062934734277804054) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 7305739392490930634764) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 8707908139066776682552) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 8781695121958818873412) (lf 1409359877)) (node (lf 25841409253391) (lf 8855301933377975222302) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 138004682096672) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9445408583757311688718) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3408225) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353741) (lf 1130533261996294212) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 9002839851673342902292) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870385950048390) (lf 94568603549726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 698136016694919176) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 8559928836122088685576) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 1044925280483049504) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10773348927599370608644) (lf 138552693194836) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559225) (lf 1130517865209397262) (lf 12953559225) (lf 12953559225)) (node (lf 70925010214945) (lf 7305793433487435923464) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887647) (lf 8781587017975575740452) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1105927) (lf 3391803) (lf 9445840960107865620550) (lf 1105927)) (node (lf 131403384971407) (lf 6715398563727063498796) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 1130512369127571492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033566408) (lf 7674584203072756809742) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 95668115988618) (lf 3195245) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015777091735) (lf 8855355995265201438784) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1044949473161969744) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 1044917583901622294) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1261038684136964104) (lf 116559775957036) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 7231799291609604079624) (lf 1728715) (lf 1728715)) (node (lf 1135041812513849524) (lf 936856480001851424) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100067236438150) (lf 7084324429206577840156) (lf 100067236438150) (lf 100067236438150)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 9076734907762302648328) (lf 942181) (lf 942181)) (node (lf 70926889525313) (lf 8560181054193896308774) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 1130512369261789222) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 8560226076996030562318) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704491029) (lf 3252619) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 9298077857433082495048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1130537662458789992) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577380161132323242064) (lf 8707691947592964833302) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85837127663780156267462668) (lf 105565196386356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 698136016963354636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 1062924286098145288) (lf 8389369885) (lf 8389369885)) (node (lf 1144050111280365782) (lf 1153035862406725664) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3154485291) (lf 9298077833243826683932) (lf 3154485291) (lf 3154485291)) (node (lf 117661167575174) (lf 1153002877058244628) (lf 117661167575174) (lf 117661167575174)) (node (lf 7315693637) (lf 9445399575458545303564) (lf 7315693637) (lf 7315693637)) (node (lf 1157564758318907584) (lf 7674737348549831868472) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 9597722763) (lf 3293523) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054918) (lf 936849887965347896) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132507057823917) (lf 828743699054985236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 3473791) (lf 2080563219) (lf 2080563219)) (node (lf 12886417590) (lf 9298239993616737894484) (lf 12886417590) (lf 12886417590)) (node (lf 16577650839) (lf 1153059509825962102) (lf 16577650839) (lf 16577650839)) (node (lf 16175145169) (lf 9076734915458884042774) (lf 16175145169) (lf 16175145169))) (node (node (lf 999886538786652302) (lf 131954281152576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 1130534357749841932) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 7305658325498614562824) (lf 778327) (lf 778327)) (node (lf 114852565098911132447113276) (lf 7305739405685070168100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11068532865973856010252) (lf 94568603549726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 1130537656955863062) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 9445561705045130936332) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 8781713129760258621496) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155659) (lf 3490077) (lf 7674737355146901635140) (lf 155659)) (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 91269867290656) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 8781695091172493295628) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 9298077843139431333934) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 1130533261190987832) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 1098959680723746836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 95667980976156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 131955757547606) (lf 1007677) (lf 1007677)) (node (lf 15101255893) (lf 7674476113383164837896) (lf 15101255893) (lf 15101255893)) (node (lf 7852679251) (lf 9445777883324803252246) (lf 7852679251) (lf 7852679251))) (node (node (lf 35736342749213) (lf 1638472) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 738675560569667598) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 9002758780282980319240) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 9002839860469435924516) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 9298077834343338311710) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 140747891277856) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 891790796242812942) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 3539297) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 7822284278442500816950) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430984) (lf 1130517868967493702) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523735087) (lf 9076689878363098628116) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214780937) (lf 112160789856286) (lf 2214780937) (lf 2214780937)) (node (lf 1466539) (lf 1130485978969063432) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 7231790284410349322248) (lf 680011) (lf 680011)) (node (lf 13724904574675183108148) (lf 1044926379994693664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 125356406571173) (lf 1966192) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 1071941932995690510) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450596896) (lf 9076680864566774104072) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3473729) (lf 9076861048134287851600) (lf 1543626759)) (node (lf 16174817455) (lf 98967589650476) (lf 16174817455) (lf 16174817455)) (node (lf 114912724082829) (lf 1062939682415673380) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 8560036925811680657422) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 9298113881832055013440) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 1130534362313244752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856946281) (lf 7305649325995941199894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 1130531058946473992) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 8781325793804024987656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975031351) (lf 936857579513495584) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825524773) (lf 9371729701549977747484) (lf 3825524773) (lf 3825524773)) (node (lf 1026932878649892996) (lf 1044920335634071572) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349)) (node (lf 141304359002305) (lf 8781695105466144456742) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 9371900847131911159852) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 1062940781927301158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 8781695092272004923406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 9298239987019668127816) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 1130534364192292972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192074449) (lf 7305793441184017317910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990895282651873420) (lf 139650057355316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 1153051255569743904) (lf 1024123) (lf 1024123))) (node (node (lf 11745452171) (lf 8855401011470265925660) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 936825693675978764) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 9445624779629170049080) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 9445624786226239815748) (lf 1204357)) (node (lf 12684992653) (lf 100066161770526) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 108862053597216) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 675618011578810382) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 3391835) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702591025317) (lf 138550143057966) (lf 134702591025317) (lf 134702591025317)) (node (lf 7584096337) (lf 1130538758749208632) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 7674584206371291693076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488007) (lf 112160655638556) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007679) (lf 138553498501216) (lf 1007679) (lf 1007679)) (node (lf 15034138836) (lf 9445363544462503018504) (lf 15034138836) (lf 15034138836)) (node (lf 16443662515) (lf 9445804904922567524374) (lf 16443662515) (lf 16443662515))) (node (node (lf 53330676293663) (lf 123158993305676) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664705601592) (lf 828747553117241358) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17114587351) (lf 7674674271766769500168) (lf 17114587351) (lf 17114587351)) (node (lf 70927023792239) (lf 7674737337554715590692) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 9445669823322025230406) (lf 10000375941)) (node (lf 12819226791) (lf 9371900839435329765406) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 828752501791981604) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 1071934784021987342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154370575) (lf 3309923) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 1130533262130511942) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8707908119275567382548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825475605) (lf 138549069316126) (lf 3825475605) (lf 3825475605)) (node (lf 2056363) (lf 1130493675550572552) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 8707529810309797806088) (lf 1810635) (lf 1810635)) (node (lf 134706483601589) (lf 1044936275599491104) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368103) (lf 2080894) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 698140415546802196) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 141302345490641) (lf 8707754990291166740488) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841393) (lf 7305739406784581795878) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 8781713156148537688168) (lf 4764917767)) (node (lf 16107552940) (lf 7822284272944942678060) (lf 16107552940) (lf 16107552940)) (node (lf 121510062301381) (lf 1107975678689460260) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 8560117990604973473806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 9298122889031309770816) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 1153035864219058256) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 7305658333195195957270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537319477261) (lf 112161863598126) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980123837) (lf 1130534357481406472) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 738665108095631368) (lf 8389402717) (lf 8389402717)) (node (lf 113039213249465437307715638) (lf 1107994367903711264) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7046897703) (lf 7822284264148849655836) (lf 7046897703) (lf 7046897703)) (node (lf 5839069255) (lf 1071941933398343700) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 9445795890026731372552) (lf 1990891) (lf 1990891)) (node (lf 141304224686305) (lf 7305793459875714990136) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 598025) (lf 3359055) (lf 598025) (lf 598025)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 1130538757541249062) (lf 7449747527) (lf 7449747527)) (node (lf 132507057873101) (lf 675621310113693716) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283269) (lf 3473789) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 9298113888429124780108) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 1153059509154873452) (lf 14430134471) (lf 14430134471)) (node (lf 141303419347177) (lf 7674737329858134196246) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86440483642843358226989070) (lf 131953610063926) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228243487) (lf 1130512367516958732) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 8560027915313891016712) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435))) (node (node (lf 24741897609229) (lf 138548935098396) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 891797948437413910) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 9002947957855609290808) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 80273610948740) (lf 3309861) (lf 9002947964452679057476) (lf 80273610948740)) (node (lf 130303739076749) (lf 7527136360068471586846) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 138004279394336) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 8559964868217642598414) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 8855301945472603127860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 1044942876092203076) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007367613317292) (lf 7674674278363839266836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 819742003734659206) (lf 1277980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 139654889193596) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 6124958618387998687240) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 828752495148040224) (lf 2007157) (lf 2007157))) (node (node (lf 6510092321) (lf 139651667968076) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664571351072) (lf 891797947900542990) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1843297) (lf 9002839845076273135624) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186097745982) (lf 9445624768634053771300) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 9076843028238220197958) (lf 13221666949)) (node (lf 16040583343) (lf 138549069316126) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 891802890870751259) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 6789140487533087719438) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3228009) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957911) (lf 139650191573046) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1130537660177088582) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 828744798566613014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038684136980500) (lf 100067101294636) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 4362575917) (lf 1130504670667014152) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 675614713043927048) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 1107986671322202144) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 8855148809891132719132) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 747682760227078164) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 8560226073697495678984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023743041) (lf 8781478932684030279718) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9076870070726705397868) (lf 11208302727)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1130504672680280102) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 8560172033800502018062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416773) (lf 1071984265065775208) (lf 16443416773) (lf 16443416773)) (node (lf 70926084186193) (lf 7231952421693516349462) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85837127537679366701088780) (lf 1425454) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12684992669) (lf 1130538755527983112) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 891787497707929608) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323383) (lf 1071971067906097184) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7046733833) (lf 9298023790048298139676) (lf 7046733833) (lf 7046733833)) (node (lf 127007083520135) (lf 1130537656821645332) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 639588115048153100) (lf 7852597349) (lf 7852597349)) (node (lf 1157564759124345056) (lf 9002893914660080746552) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13422895238) (lf 3539279) (lf 13422895238) (lf 13422895238)) (node (lf 93091568025198314593337380) (lf 8855247898978539700270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 1130511270958104632) (lf 5033746447) (lf 5033746447)) (node (lf 130307900154029) (lf 8707538824106122330132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 139651667968076) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038103) (lf 1153059509289091182) (lf 14967038103) (lf 14967038103)) (node (lf 16175177937) (lf 8560226081394077073430) (lf 16175177937) (lf 16175177937))) (node (node (lf 86441664369572064459407374) (lf 112163071557696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 9076536749378697986056) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 8707610890496253411364) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11068532865973856059428) (lf 7084324430306089467934) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 1130533258909286422) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7674674273965792755724) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 8781695115361749106744) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 4630585349) (lf 3326247) (lf 9003056050843736145988) (lf 4630585349)) (node (lf 34637770711055) (lf 105563719991326) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012041) (lf 134150821412896) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 738668406630514702) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353737) (lf 1130534361507938372) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574767) (lf 9445561709443177447444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386419851398) (lf 95668115193886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 1130481580922486792) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 8707502788712033533960) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 1107975676205760544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559293) (lf 1044920335231418382) (lf 17248559293) (lf 17248559293)) (node (lf 12987084341976450695248) (lf 7674728314962298044424) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304358887615) (lf 9002947946860493013028) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 936838892849070116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8560027918612425900046) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988614) (lf 3244397) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802505339063) (lf 112163071557696) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158293) (lf 1130531063778312272) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788374702) (lf 1062931982679539734) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 237595) (lf 131952938975276) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 1130512367248523272) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 7305586267904576503816) (lf 2056403) (lf 2056403)) (node (lf 1103514964915290292) (lf 1044942872669356064) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 126456052433063) (lf 94568469331996) (lf 126456052433063) (lf 126456052433063)) (node (lf 117111747289221) (lf 891797948303196180) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 9445669789237164769288) (lf 942183) (lf 942183)) (node (lf 70926889394241) (lf 8560226090190170095654) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 936839992360697894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 8781587005880947834894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704687637) (lf 3309943) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 9371864833728054919240) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1130538761970434152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 8781478923887937257494) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103914386137229) (lf 116560312827956) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1130481581190922252) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1071931485487104008) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365750) (lf 1062977062656868384) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7181017131) (lf 9371864809538799108124) (lf 7181017131) (lf 7181017131)) (node (lf 126457260597382) (lf 1153059503249293332) (lf 126457260597382) (lf 126457260597382)) (node (lf 7315693605) (lf 6789077436038792790028) (lf 7315693605) (lf 7315693605)) (node (lf 1157563658807279808) (lf 8560181064089500958776) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 9371765740242601426990) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588385046542) (lf 1130517868027969592) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091597) (lf 891794094777696276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838659603) (lf 3506559) (lf 5838659603) (lf 5838659603)) (node (lf 12886417588) (lf 9372026969911710318676) (lf 12886417588) (lf 12886417588)) (node (lf 135804116164759) (lf 5460866824533992112136) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248952529) (lf 9445669796933746163734) (lf 17248952529) (lf 17248952529))) (node (node (lf 999903581552459926) (lf 1572928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 1153059502712422412) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 7674593206973476683784) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 7674674287159932289060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611234469) (lf 7527055295275178770462) (lf 11611234469) (lf 11611234469)) (node (lf 13490512069) (lf 1130538756467507222) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 8560181039900245147660) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 9003074058645175894072) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3522845) (lf 8560181070686570725444) (lf 1161938600137375748)) (node (lf 12684992677) (lf 98966650126366) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 137999849668640) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 9003056020057410568204) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 116559910174766) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965261) (lf 1071957876786708536) (lf 7583965261) (lf 7583965261)) (node (lf 130307497500845) (lf 1107966880112705556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 138552827412566) (lf 516147) (lf 516147)) (node (lf 14430150857) (lf 8559919828922833928200) (lf 14430150857) (lf 14430150857)) (node (lf 7986896979) (lf 9076861016248450646038) (lf 7986896979) (lf 7986896979))) (node (node (lf 53328528793629) (lf 138551887888456) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 1130493675953225742) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 9445480638052814864392) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 9445561718239270469668) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8707800060372300988486) (lf 10000343173)) (node (lf 11745452199) (lf 8855392005370522796062) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 140754333728800) (lf 13758980235) (lf 13758980235)) (node (lf 7047258185) (lf 936826793187606542) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828892453707908) (lf 3162467) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 1044943975603830854) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567834670) (lf 8560226080294565445652) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3825475607) (lf 123155906297886) (lf 3825475607) (lf 3825475607)) (node (lf 1466523) (lf 85221278220296) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 7305577260705321746440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724936101521842143284) (lf 1107976775717404704) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 125355869642884) (lf 138554572243056) (lf 125355869642884) (lf 125355869642884)) (node (lf 55531042086981) (lf 1130534357884059662) (lf 55531042086981) (lf 55531042086981)) (node (lf 12987084341976316379168) (lf 9445615746041636225032) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445881521099197104318) (lf 9003056033251550101540) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 9445795929609149972560) (lf 2617368583)) (node (lf 16174817453) (lf 9371756731943835041836) (lf 16174817453) (lf 16174817453)) (node (lf 130305886871749) (lf 1071946881670430756) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7231952417295469838350) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9371900858127027437632) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916741) (lf 1130537660848177232) (lf 14295916741) (lf 14295916741)) (node (lf 70926084202605) (lf 7674584207470803320854) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1062934733338279944) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9002686722688942260232) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386390102) (lf 1044943972181000224) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 2617548809) (lf 98966515908636) (lf 2617548809) (lf 2617548809)) (node (lf 1026937276696404100) (lf 1130531059751780372) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990885) (lf 9445777875628221857800) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 9003056034351061729318) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 1089971177462849682) (lf 8855401020266358947884) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898083468) (lf 1130533259983028262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630434348) (lf 9076842997451894620174) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 99516339626117) (lf 3391869) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 9372026963314640552008) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672278) (lf 1130537662727225452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175194345) (lf 7674728322658879438870) (lf 16175194345) (lf 16175194345))) (node (node (lf 8117414155484147122316) (lf 105565330604086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 828747552983023628) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 6789140484234552836104) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 1108016358136594464) (lf 1040507) (lf 1040507))) (node (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 828747553654112278) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1062926485121400844) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 8560226100085774745656) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8560226106682844512324) (lf 1138823)) (node (lf 15906349229) (lf 9297978755151535980574) (lf 15906349229) (lf 15906349229)) (node (lf 14027399365) (lf 138001997414432) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 6051207674188580175886) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 1153059505665212472) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 8781388850795878055956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532423) (lf 116558702215196) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 139653010145376) (lf 417835) (lf 417835)) (node (lf 14363033800) (lf 5534662808028219293704) (lf 14363033800) (lf 14363033800)) (node (lf 16577880275) (lf 9076897045045469675542) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362346525) (lf 131955086458956) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1130504671069667342) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747998) (lf 8560181053094384680996) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 8707908146763358076998) (lf 11074117765)) (node (lf 11745419407) (lf 8855401012569777553438) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921869) (lf 1130504672546062372) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388489) (lf 1107963581577822222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448981879698046982) (lf 3342691) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 117659958689846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 1071965573368102982) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 9076843000750429503508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825377289) (lf 139648580960286) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 747682759421771784) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 9002677715489687502856) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1062950674377408544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691372583) (lf 139654889193596) (lf 3691372583) (lf 3691372583)) (node (lf 11953940561512800755716) (lf 1130485979774369812) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101305041) (lf 8781541966586139164680) (lf 15101305041) (lf 15101305041)) (node (lf 70927023841377) (lf 7674674288259443916838) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 9076861061328427384936) (lf 4765048839)) (node (lf 131954281660588) (lf 7896071249239915102252) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306155323589) (lf 1153011674963247140) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8781478919489890746382) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 1153059507275825232) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084202577) (lf 8560036930209727168534) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 33537050976269) (lf 116559910174766) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 1098963530357309448) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 747672307484590088) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 1153030364848504864) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7046750217) (lf 7896071240443822080028) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504451858438) (lf 1130534358286712852) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 133056612319460) (lf 9445804897225986129928) (lf 133056612319460) (lf 133056612319460)) (node (lf 141304224686273) (lf 7674728341350577111096) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9195012228) (lf 3408207) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 1153012774474874918) (lf 5436399631) (lf 5436399631)) (node (lf 132507057873069) (lf 6789077440436839301140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 3506557) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 466997) (lf 131955086458956) (lf 466997) (lf 466997)) (node (lf 16577650899) (lf 1130537662861443182) (lf 16577650899) (lf 16577650899)) (node (lf 132507057856721) (lf 8560181045397803286550) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664234464075638292494) (lf 1490998) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341871) (lf 936833944040112140) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 8707601867903835865096) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 7305658340891777351716) (lf 2056427) (lf 2056427))) (node (node (lf 59926403964941) (lf 139648446742556) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1044920335768289302) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 7674584201973245181964) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 9076734934150581715000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1089541) (lf 3162407) (lf 9445669822222513602628) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7822284265248361283614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 129752774836256) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 8781325797102559870990) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3318163) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 105565196386356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 1130531062973005892) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 8560117993903508357140) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 138548935098396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 698134917183275016) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 6789041405042750504968) (lf 761939) (lf 761939)) (node (lf 68727329415253) (lf 891802890870751264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3557138469) (lf 131955623329876) (lf 3557138469) (lf 3557138469)) (node (lf 12953575609) (lf 1130512367651176462) (lf 12953575609) (lf 12953575609)) (node (lf 70925010329633) (lf 9076626821371245559816) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457101795695841518534718) (lf 8560226089090658467876) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 9445777909713082318918) (lf 13221798021)) (node (lf 16040452239) (lf 139648580960286) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162573) (lf 891802896575283236) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542600) (lf 7231862345302922264590) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86871016292486) (lf 3309929) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669491) (lf 8855337980866691924032) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 1130538759688732742) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374758) (lf 891795194289324054) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1261038683465875464) (lf 105564659515436) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575901) (lf 882790748243132424) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 6124994647185017716744) (lf 2056415) (lf 2056415)) (node (lf 1135041812513980628) (lf 1153022668266995744) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338427527) (lf 86871887822876) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 1130494775867523092) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 8707800026287440527368) (lf 843877) (lf 843877)) (node (lf 70927023611969) (lf 9002839861568947552294) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 9445840982098098176110) (lf 13355786375)) (node (lf 3691421747) (lf 9371810775139363586092) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1130511269750145062) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564993069) (lf 7674737325460087685134) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1946329107) (lf 3162487) (lf 1946329107) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 8855355999663247949896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 1130534363923857512) (lf 14295802005) (lf 14295802005)) (node (lf 70926084153425) (lf 7305739397988488773654) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 85837127663781805736280084) (lf 138550143057966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 1153006725885853704) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 936823494652723208) (lf 8389369933) (lf 8389369933)) (node (lf 140204310192311) (lf 1098992666072973344) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7046897673) (lf 9371810766343270563868) (lf 7046897673) (lf 7046897673)) (node (lf 127008023044231) (lf 1130538756333289492) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 6051171644292049518604) (lf 7047258181) (lf 7047258181)) (node (lf 1157564759124345024) (lf 9076680890955053170744) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13422895236) (lf 3211601) (lf 13422895236) (lf 13422895236)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698319) (lf 891813891691561016) (lf 7449698319) (lf 7449698319)) (node (lf 139104396091621) (lf 9076473705580984451092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087519248516) (lf 3408255) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 9372081008709192351820) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577650887) (lf 1130538762775740532) (lf 16577650887) (lf 16577650887)) (node (lf 141303419314385) (lf 8707800033984021921814) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014031999119) (lf 116561118134336) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 1130533258238197772) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 9445471630853560107016) (lf 8523620447) (lf 8523620447)) (node (lf 114852675792889672658288700) (lf 9002758795676143108132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11068532857727317475340) (lf 7822194193255813709854) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 1071941933532561430) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 8707691942095406694412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 9003056044246666379320) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 4630618117) (lf 3391789) (lf 9076843027138708570180) (lf 4630618117)) (node (lf 61026049777679) (lf 9298023791147809767454) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 138005084799008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 747675606019473422) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 3473761) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 1130537660042870852) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584210991) (lf 7674737328758622568468) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214780949) (lf 98966650126366) (lf 2214780949) (lf 2214780949)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 5534689829625983565832) (lf 778323) (lf 778323)) (node (lf 13724936101522781798484) (lf 1153011673150554144) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 125906229502117) (lf 1753174) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559289) (lf 1130531059349127182) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600452128) (lf 8560172030501967134728) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140204310388959) (lf 9076734923155465437220) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9003056057440805912656) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 9371729710346070769708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1130517866685792292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 8707601871202370748430) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 3260781) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 7896161332227578953792) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1062963871671484496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 1071939182068498454) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 253979) (lf 1409068) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 936833943771676680) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 7674521149379438624776) (lf 1728667) (lf 1728667)) (node (lf 1135041811574325428) (lf 1062957271447273504) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 126455515504774) (lf 7527055294175667142684) (lf 126455515504774) (lf 126455515504774)) (node (lf 125907840311429) (lf 1130512368053829652) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 8707908112678497615880) (lf 942187) (lf 942187)) (node (lf 70926084087873) (lf 8707800042780114944038) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1130517866820010022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 9076734911060837531662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 8855401035659521736776) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1153049058358591592) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 9002839852772854530070) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 846763051944411276) (lf 131953475846196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 1130484879725854732) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1098953083653980168) (lf 15101305037) (lf 15101305037)) (node (lf 1144050111280234678) (lf 1108013059601661984) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11745468587) (lf 8855392004271011168284) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 85222217744406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852564549) (lf 8559964867118130970636) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8707755016679445807160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 8855301942174068244526) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 1044936279022436408) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104396091565) (lf 936830091722489876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 138552693194836) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 630578716770140168) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014928) (lf 8707908120375079010326) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 999903581552459918) (lf 138551351017536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 698139315632504846) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527037) (lf 8560118002699601379364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11611234445) (lf 95668115193886) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 1153006726825377814) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 8707800028486463782924) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 9076861034940148318264) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 8707755023276515573828) (lf 1106053)) (node (lf 11611185293) (lf 7084369466302363254814) (lf 11611185293) (lf 11611185293)) (node (lf 15638012103) (lf 101165472088096) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 9076842996352382992396) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3539287) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859493557) (lf 131953073193006) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 1130534360702631992) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 1153002877057499156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 139652339056726) (lf 516139) (lf 516139)) (node (lf 15101255881) (lf 8707493781512778776584) (lf 15101255881) (lf 15101255881)) (node (lf 16577896691) (lf 9445795897723312766998) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362346527) (lf 139651399532616) (lf 4362346527) (lf 4362346527)) (node (lf 70922862534689) (lf 747682759824424974) (lf 70922862534689) (lf 70922862534689)) (node (lf 17114603743) (lf 7231952413996934955016) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 7305793448880598712356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8781587036667273412678) (lf 11074084997)) (node (lf 11745452175) (lf 116558836432926) (lf 11745452175) (lf 11745452175)) (node (lf 128656552321162) (lf 747687708499165220) (lf 128656552321162) (lf 128656552321162)) (node (lf 7584161865) (lf 1044913185855111182) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 1130531063107223622) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 8707800032884510294036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825393673) (lf 131951999451166) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 137997836353544) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 7674512142180183867400) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 1153012772662198304) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125356406513796) (lf 139654083887216) (lf 125356406513796) (lf 125356406513796)) (node (lf 46734412128261) (lf 1130537656418992142) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321425) (lf 7674737322161552801800) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 9445777891021384646692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 9076870055333542608976) (lf 4764852231)) (node (lf 12886327468) (lf 7084369473998944649260) (lf 12886327468) (lf 12886327468)) (node (lf 112713566560397) (lf 1130534359360454692) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 7305739393590442262542) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 8855401031261475225664) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416787) (lf 1107999867945271376) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946257) (lf 8560027923010472411158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 105564793733166) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1130533257969762312) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 9076473698983914684424) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386390070) (lf 1062958370958917664) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7046750245) (lf 7084369465202851627036) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276964839556) (lf 1062934734143586324) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925351) (lf 8781713103371979554824) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 9445777892120896274470) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 73733) (lf 3490125) (lf 73733) (lf 73733)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 5436432455) (lf 1130534359494672422) (lf 5436432455) (lf 5436432455)) (node (lf 110016824881924623227781164) (lf 9076861011850404134926) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117108525670533) (lf 3416479) (lf 117108525670533) (lf 117108525670533)) (node (lf 466999) (lf 138551887888456) (lf 466999) (lf 466999)) (node (lf 12618104422856248573974) (lf 1108015261108060268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248952559) (lf 8707745990788493377558) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302559) (lf 112162400469046) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7305649318299359805448) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 1153052355081388064) (lf 2072827) (lf 2072827))) (node (node (lf 1053937981860438154) (lf 131951865233436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 1130504671606538262) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1107962482066194444) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 8707800052675719594040) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8707800059272789360708) (lf 1204359)) (node (lf 15906218125) (lf 9371765731446508404766) (lf 15906218125) (lf 15906218125)) (node (lf 15638012101) (lf 114359611818016) (lf 15638012101) (lf 15638012101)) (node (lf 16577798375) (lf 6789077437138304417806) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3473755) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 1130512371275055172) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 7231952420594004721684) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 123155772080156) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 138554572243056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15034138824) (lf 639585916024897544) (lf 15034138824) (lf 15034138824)) (node (lf 16577880243) (lf 9445831926520331796502) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509830173) (lf 1671244) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705601568) (lf 882790748645785614) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 17114587295) (lf 8707691939896383438856) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634747966) (lf 8707755005684329529380) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 8781695123058330501190) (lf 13221601413)) (node (lf 16040452263) (lf 117658348077086) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 882795697320525860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1152999578522615822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 1130534361642156102) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 9076861015148939018260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825475593) (lf 95669054717996) (lf 3825475593) (lf 3825475593)) (node (lf 9224227824150015983770) (lf 1130494775062216712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 9076464691784659927048) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 1071957873766367264) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10847144912193109417990) (lf 7084261378811794538524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565910847266820) (lf 85222083526676) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821469) (lf 9076689871766028861448) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841345) (lf 8560118003799113007142) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9076870068527682142312) (lf 9597689991)) (node (lf 16107700398) (lf 8855301941074556616748) (lf 16107700398) (lf 16107700398)) (node (lf 114912724033677) (lf 1153059504323035172) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 9002839848374808018958) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 1062977065811017832) (lf 14832804037) (lf 14832804037)) (node (lf 70926084186217) (lf 9076545764274534137878) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 51129237020685) (lf 117659421818926) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058205) (lf 1130537656016338952) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 828737101985218568) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 1044949469739221024) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825508361) (lf 8855301932278463594524) (lf 3825508361) (lf 3825508361)) (node (lf 127008023060679) (lf 1098959680723705876) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 9076897037348888281096) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 8560172056890246201400) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 109960357789828) (lf 3440975) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376005647) (lf 1153059504457252902) (lf 6376005647) (lf 6376005647)) (node (lf 139104127639757) (lf 7305586274501646270484) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954848892909928580) (lf 3539325) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532537) (lf 9298239989218691383372) (lf 532537) (lf 532537)) (node (lf 14430134423) (lf 1130538762373087342) (lf 14430134423) (lf 14430134423)) (node (lf 16175177961) (lf 9076689879462610255894) (lf 16175177961) (lf 16175177961))) (node (node (lf 86441664369572614550798358) (lf 138550679928886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 1130517865075179532) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 8781388844198808289288) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 7674593222366639472676) (lf 2072701) (lf 2072701))) (node (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 7231952416195958210572) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 9445669815625443835960) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 8707908145663846449220) (lf 872488965)) (node (lf 1433647) (lf 7896071241543333707806) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 130852286480416) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 9076473702282449567758) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 9298059832039456702516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178579145) (lf 1062957274601717828) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856929839) (lf 8707691946493453205524) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851410) (lf 139648446742556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548443) (lf 1130480481410842632) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 7305550239107557474312) (lf 761931) (lf 761931)) (node (lf 68727329415221) (lf 936838887815544864) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6778363941) (lf 1736788) (lf 6778363941) (lf 6778363941)) (node (lf 17248559295) (lf 936833944174329870) (lf 17248559295) (lf 17248559295)) (node (lf 70925010313297) (lf 9445561702846107680776) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358953199) (lf 8707800041680603316260) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 9076861042636729712710) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 6641611587432091074604) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 891802894427799588) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582792) (lf 7305649321597894688782) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 95667109314694) (lf 3178861) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091751) (lf 109964048269376) (lf 105015777091751) (lf 105015777091751)) (node (lf 1089988771796639890) (lf 1153059506604736582) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372026984762366017710) (lf 936831191234117654) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261038684136980488) (lf 112161729380396) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 8389140541) (lf 1130511267736879112) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 6789077433839769534472) (lf 1826971) (lf 1826971)) (node (lf 1135041812513980596) (lf 891820483057057824) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 127005875298439) (lf 9297870667660967264284) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 828747553519894548) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 8781587002582412951560) (lf 876645) (lf 876645)) (node (lf 70926889525345) (lf 9445561719338782097446) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 11289920813158069854226) (lf 9371846803936382615596) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130305886822541) (lf 891803996086911014) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 8781541969884674048014) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 3211639) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 112163608428616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416725) (lf 1099005862830047336) (lf 16443416725) (lf 16443416725)) (node (lf 111225898279995991999184976) (lf 7674674279463350894614) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85837127663781805736280076) (lf 139649654702126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 1153059502443986952) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1044909887320227848) (lf 6241755165) (lf 6241755165)) (node (lf 135805189939383) (lf 1107999865461932064) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 126458200129735) (lf 1153002877057458196) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852630117) (lf 8559928838321111941132) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124213952) (lf 9445615772429915291704) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 1130512370469748792) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823949) (lf 9445408587055846572052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 131955623329876) (lf 12416630964) (lf 12416630964)) (node (lf 14430036119) (lf 1153059509691744372) (lf 14430036119) (lf 14430036119)) (node (lf 17248952553) (lf 8781587010278994346006) (lf 17248952553) (lf 17248952553))) (node (node (lf 855771350710796430) (lf 123158187999296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 1071941932861472780) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 6789149491433807593480) (lf 6510338079) (lf 6510338079)) (node (lf 114852675792889672121417788) (lf 9445480653445977653284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11068532865973856059404) (lf 7895981169550786134046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532530700077006856) (lf 1130534358420930582) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1892455) (lf 9076626823570268815372) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 9445777902016500924472) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 4630683653) (lf 3457325) (lf 9445777908613570691140) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 109961766567966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 135250333057056) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 828740400520101902) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 3490145) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 131955422757064) (lf 1130538759554515012) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523735147) (lf 8560181044298291658772) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675913) (lf 100066161770526) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 1130484879457419272) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 666607513789169672) (lf 778315) (lf 778315)) (node (lf 13724936101522781798452) (lf 828753594659684384) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12987084341976450695200) (lf 8707745983091911983112) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881521099734106334) (lf 9445669804630327558180) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 9076843033735778336848) (lf 2617319431)) (node (lf 12953444525) (lf 7084360466799689891884) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 1044925283906158628) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8855392024062220468288) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 1130533262801600592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144045712696983726) (lf 1107967979624333334) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286299) (lf 138550008840236) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 1130517864806744072) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 8559964864919107715080) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 1107993268392067104) (lf 2023543) (lf 2023543))) (node (node (lf 126456052375686) (lf 8855220867485170778140) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026937276964864197) (lf 936833944576983060) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1594336947366314084) (lf 8781695088973470040072) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 141304359002353) (lf 9445669805729839185958) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1044926383417786406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 9445669792535699652622) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 123158724870216) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 1153059508886437992) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194349) (lf 9076626829067826954262) (lf 16175194349) (lf 16175194349))) (node (node (lf 990878240020267148) (lf 1474612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 85221546655756) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1107960283042938888) (lf 16980386013) (lf 16980386013)) (node (lf 1112522164304265398) (lf 1153049056546455584) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 738675561106538518) (lf 126458200121478) (lf 126458200121478)) (node (lf 6778560549) (lf 9445408582657800060940) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 8781541992974418231352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 1130531062167699512) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 1044916484389994516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 86871887822876) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 139652204838996) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 6789032397843495747592) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 8781695096670051434518) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140077751713934) (lf 139650862661696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 698140415144149006) (lf 12819226783) (lf 12819226783)) (node (lf 1040479) (lf 8707610875103090622472) (lf 1040479) (lf 1040479)) (node (lf 9445872513900345131228) (lf 8707691955289546227748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15906218155) (lf 9297942726354516951070) (lf 15906218155) (lf 15906218155)) (node (lf 110514274869385) (lf 1153059503383511062) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 9445669791436188024844) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 9003083065844430651448) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p35714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3216ac2d506360b5a8e7c5e30c691fce46c87f2a39b13dc1ee51cb8016001c08951c9800e04528e3c41b00e90a7602d83da85330a741898298a18f018486351c589ea0f5a3a2c5bf0e8a229c47088d6a38714b4293837d0f45046e011806d001a028208bc11b001e045a8e0d1c123863c640e78f2aa387074c0ea8f12a383355c6a781d11a9546fe01681a0a37b0d842bb913c8e7b0bbc54a47398e7a171439c469380220244423468f8d26170c34751bb882e16ca8dcc55f09361f2c2d951b7892a157423251b591d6207e465881ea367057c06388469047212441151b183b2088a8d7c5f3035146b603c809ca3570c5c188858902f946a614d82f4a34f0aec15a832ea34b05244f351a386f20b3a8d0c0c70229467e7f28fe90d863f9a8cec0c701e5466e03c80b6a33301e405051978ed21d9c3eb47618e1e09923aec75d0b921d82848c1412122150a8c8c0e12321070630e81c0a32b02dc0ef80790429464e15588f7106b237441a51918ace05828c7c4270a85463609f8162a31701e404f5189828a04fc04f44ad895a1c428c3c8b1230b2384467518380f202d28c0c1df002545fe03e8426a2fb0524487479b84661e6c35b517b8012109a8bcc04d0799234646188d0a2ef0964197517585360bea8b9c03301dd45c630c85cca2df033c27784b6a2db0c5c2a1516b8c32014c0de5169801e004405a516787ea0fa459d487d91ba21f2463c763118d459620880290789458e2e6876b0e1a150a8b0c60d0c61457e85e819891cb14243ed47e591ca1f9444c859ea2bb237c42a515b8a5e150422e515980a201ba736c129024604bc73647738ec61dca8abcc11178604a408e8b4100a22fb28aacbab1642047458e4bab8252048c5d547098ed61c228a9c5d507de0eb28a8c1ff065d1c263848542a29f1cc43c1514d818e03ba21dc4210a9210ea052c58f07061e92051c0a30012029289ed13d0b3d452e2b183b308b945263b4858b0eaa1e8a8a3c13d06ce03f40b75145827a0dac0558170a20b0d7c88251438e5a1c9c2e65141868219743bb513f8b4244f61c7913b913e2284422417b828205ea3c2c76906ee161c3e487a30c2a0d2c2af8785227318fc07851378b0e1da43e4913586ee1e92899c4e50fce202a898cb090f562c3207ac5690f0903c63b387830f0a1c1c2f485cc800703c400580f48003000c0008433011544be013912d8be20a2c0d3407580ea001c039512b80a201ca894c0330781449e3228426a243017c89051258b421e4c891d06d112d1fe646e87f8a24313fc86e511f87021e9a88ec5e5077d446e15e81bea2330df485b511789ae142a88ac613037943d616690f4a22701fc11b80b2a223178c318510f84c20cba886c56308c1442e30883dca21309641685107806603ca882c337071d440e0638118a2030ccc833c7b320cd1e9e3b487a6a1ff00d400950fd8de6128287dc4ab0a85234e2f58453077d230646f88c08fc71f8c4694ba3974a2e8c2a150f98be600d41e150f7912a214a87ac7070ebd43ce27b840107b1100e20190f18c220f6a877c4f708020f72876c0c9065d43ae018829101e5020e0a28082845708ac112832ea1c3020405a4807a1c2201a874c7e9101942062f6868c90e3420443850e78c7e1ad2872c7690382186430e87a6a1c7187c1ed48038ac2200a870c8f3112d437e07380e10025437630d83dea1b722142d050d98c3e0f7a860c13f2181435e2ae849508b9435625584da8fdf23643f750bf827e42fa435c8f310d522ee46c88baa1a71c1c39a50d18aba1172867c55f219b0d44865c7670f094326470884ca18f187c0df50c591762364427488191e62202861c7fd11311fa63f48870903b239c40e4885a0ee2262441c8a111091f9e3f38882918b04fc46250c18ad642fe1a48162a17b214c44a8812a17715a423150638ad6418a85cc83111ba1ffa834c5bf20d2212a462c56d118942de3b487a0a16b213447088b0a16705040a280b4918b0d5c0b146d9918a1b62858c83111ba23a231cc5c10eb518de31b85c10c7142be2e485cb0d6942b62e085c30d6923c63f588ec918b23c447988c491931fa446450aba0da238a854c7650afe1a643c650a785b24296191823ca147025c0b150a1814e08f2833c7650d32419a84fc4250a8542763b383550d0e1e1a40ac7631029426e0e38f1aa133015c05a5097914a0e3284ac8410ffb239c3fe5093816205f2848c0cf02f520be473882ea11f129c272508d8132066c10a508b80be0f6a844c65903ed421e12c908583ba0d341975083827615640aa48a5a0ee2102423c16302be0d3c07948158ab21dd235ec5ef07891aee46f881481771aec2e386bc817302e400680ba8fdb1fb4423482b8fda20aa3efc7df114a16fa840c8cb11f1209e4658826a0ff196436c507d87020dcc3ea482591e6209283dc0c7002541e60a0817c918f1b643bb88c720ef239c4725075809e02d2839c83f20e323cc403506f91f6203e450880ea0db23cc478506b8b7e22bc834c8df1149419e1b1857f0f2641961c788f111e620fa831c13f0136200e1a981628fd71fac4015061927a02244c74393891615cc2d04161827e05821c8c39305fa0e4282fc13b0a9a0cd40c88154a0bb04f42bb836102dd416e211845aa0b3122c2d2c48315d9168e2d285130b45415e172835d0721) (ReplayFast.packedGroup 6 0x3cc076832f09a21e848fd816310a6479c44a88ab103216fc0d7863b042e079a91fce39187a30ec17d8285065e11dc7cc860d0dca08a432386b8a44348846b4523d813603ba91dc7070eb148e66b4805d244148ae8e3922aa3f71e848fd52378b961ae2915d22b1f15477637291dca4573dec6b481c91ede016471c8613246e016471c8613036211dc9155237837608bc8ee52358bba12f41d75233804a01ba918c61108160f6a917c02500d9489608e8f1680cf3e5403392251ad121660958f168fe71fcc42c522d8ace057a915cf990dca18c4914c5c30d71489e3078630a44b106c4c152239e2e03dc61d8e39243b05dc907c16912511a5e01786968f43135426b87a11f11483614684d70e7547ce13d8227065d47c61428279065d473631e8662a0d318f483442b5856a0aec8f348db8c22101c8e648cf845a44523a5c2b3065d1a5e22b83c288ab115422385428b6b179490e40679f2a019c2e785b50c221bfc3188f890dde17647cb45b5919e236c7b78f8b23e2483c2e485c70c1a3e640e48f7b23e21bbc31b8f9d007e173c00c840f1f1217747cd91f31f3e1e2c2da922705ed16d62ee8f9b0b7216d461e8c3b053e1d2c76282b3057248340d7881711c2213434b832f08ee38e4901c2272405483661e8c3b042e087471c9203065e08341cc8248a40707fc8fcc07f03cd47ce1ce88d4a3e3173c61e8f970bae17647cd8f8911ca17248a8c40f09a618dc39d911d0e6a1bdc1a880f491cb103c31a48cf8b9e183c46786351f2e17642078f8891b7173c3098635081e3e242ec920f1f2d1e862ee8f9a8efb1c2c19742cb858a0b2c19746978b9e1df439b8735069a12e434784290755019e7ca80670bc21a5c308920c8d2f019c4678f8b241e17242e386130c1a3dbc0e48f7b1f323e7461e869705f20e741ca8f9f0e8f1e8432746978dde18dc2078f8900323e7430380410bc230f461d829f0d2e085c1bc81af102e206c470883d109a21741d682d708523b1434682b3041a454234bc29f1f323e7430388e51f3e44643c588db1f361c043a38a8d1622235c34b88a791c2229c2df48db853e181c02088db10a6225440c81af14d71a7458848db987a30ec1d683af085212e4344868d0e761df40ff8259051a0cbc74582b9023e3b123a5c60705ae138442d874b112a236a472cc3d18760e7412482fb041a07fc12c832f0572488246ac77b11ca1cd2467c5e10c1e48323f1c7e310a51e6e46f88d48e3f1e2c35246ff8c220ff4330c5e50c69193e3c589aa80cf48147c5804123e23dec9118f6f0c9e183430780670cc23e747cc8f97187a0bdc17c8399073a0e5478b8f9f0f4204a43c58e8b051a3e6c3c08771162519867cb860d1f3218f43078f9d0b821724305829f0dfe215c42d88e1112a22e4453884d103216fc0d78701042e3e6c1438f89075e12e4901873505e21dbc12782470d8207a433042878e023e6c61e840f09a618dc9018735223a1bdc14380f48dff18347cc860f1f3a171c2e4871f0c561bfa38fc60b079a137438f8f891f323e7416b8ec5053e1e6c7cf91190d8a1e2c588479b8c6e18f4305839d0f36214c426889511c222fc40c9225035e37b410b869d086e09240f486628f3730f461d91f9075a14242d485af085210dc8b7854322fe37b238fcf9d1f32103c31b86ff8dee3e7c88c86558f162ba2327cf9724463dbc30580410c9e0bdc17c8267073a3c5c7cf812302523b14745828d018e3e6c08c877109ba13e41e68f9d10ae1c0447088cf0e3d193e7cb801924463dbc3058041053e47cc7ce86ff0b8617942f18f891f361c043278853112a22ac40c85bf035e18f432a464f9f3a3e6c380829f1ede182c7cb83ad075e10dc25e8ded1d16193c2df88a711c2205c91281af0cab3e6410b86e50d71193e7cb8c3d187618f432786550ca23e64372879b161e29ac1aa87808f3700ac3cd839d05f6096414282d9065e031c03d80128dff3e5c9118f6f23e63e7414f860b008218c431a86f70dca103c7cf91191f323e243c5922910a6213444a88e11156489437f8ded086e2bcc2e6842308bd48a67cb86310dca3e6431e92231ede47cc7ce8635081e3e2414f80190c1601041d683af086e12e46f6922511c2229c2df870124063e6c913c28d1d1604a478b52258c16205c0d78217043a466c71c51f38582488237fc5c50dfe18c42df86e523e5488e309911b2443474476251f19f1607247b7861323e206f290fc63f0d1948761fe862ea4370afc0df521980360eba90bc63f0d71485636d860d0d71484e36d90e6a423184c907c5e1241b1bbc31851d9a3b21a22905c7070ef61cd2904c7fd1011481e0f2832ea40b184420383daa4071bfc3808f9b0bc61cea8fcc50b0a1e12e420791f8a3e347c4900c22d1f3211dc71c51f5806647d28ffc6130dee18c28fec613223547ee25c84d523f30ebc7c44019802a006c00c8e8b1f1213548fbc5e523eb103c1e251f38c7a3e628f8c22f222947be1c1858f02f546a61bd91a8a3db1c043a451eb800e17bc26983c4a3d3135407751e7841607f419751e5a192215a8f1c007001e135c14680f2a3c31d743af8615226d477e299845a89e713cc2778542a3bb11dc7cc51db8d1647662e58734a3af1d6c35885cca3ab268c34c89aaa1c7018487151d38bde134c8b251d182463c5a16bc60709c2)) (q (ReplayFast.packedGroup 6 0x227a433c8a110cd12a644a84a88fc322543f0485b912a216a432c8cb10c9217e465885e90632374418482d91ce20b23eec8e70fb9218e4738862907323cc41c483391e620ca12bc8c304ad21de46c8876800b237c00245bf915a16fa445c8ab0b7d222645485be8a4b224c2924879911a149241dc88f0a4920e64448524905b222c29244a990f212a2187c83b061d1f7641c830e84af20b412b40058fba00123f0c7e1000945263bd85e923b545162e5868aa26b04fc91651138c2e0f5a256c76b095903d63b380f4a1e716048a250ef8ed244d284ec05f21e5417602f90ee9f3f01648894803827e200a068c14301a11c463b587108f3f1da43cf47a38ed21e8a3d2c7690f493e760c5905c82bb04fc0ae415f827e057a0b2c13f02c9192e3b6864a8f071d9c3c147818ece1e023bfc7670efd05e60a0817882ff05040bf4177828205da3c3c7670f0d20561a188149f37186c8f54f9780ba47f2467c059119d3e2e1be9148814b1da40524f6f8ad24272762c047009a38c271cc323063a0b426b4c1491225238617b834505f100667628f8b003201347b78d6911c20144023921d1c713e260048f17845a02da762cec51ad2238402884f707b13b162048d689d17014c11681bc91c33a2c6b488e100a63b140258ded1f153a2e6b488e100a600646f6c61f187b10241ed48e19d8a23847b74c3b8d8618a2448c525061e474c44848e1809235a400c8859881201d242ac0110139213630b83da8d2f0c6c18891a8803335a400c82bb87c201d20bec5eb0d2d006678b82bb1d1635a47ce8ec510b249747c4801f00a23e6c00c8f8b0bfa30ec03680231bda052442a862902fa13741e6885711c221341d780db1226257c1a7815c82fb1b046b4805100da008c0058019187a30ec08c811505720acc0be9223073a0e647cf832f0d9e3e5a911cf7b05f505f678b8e8b1bda052461d817d0a4e057c4894855803e22c445788e111be213442a83af079a12e426e850b24b6244a7cec2bb244a3a2a7bdc24f210a094215dcd69004a0aec92f8ec4857735a47bd804f1f1621647cd80190bfa0aec46f88af0c521b04911839505f20de412742bb80323e2c2fe8855079a0b5c0808f9d12da0aec91151d1849e0944843c379210d3dee9178d6890b321648e88f7a90b300647c58d691ede014c42c83e107ca3e246b4921b805201ba8e9c8a1107521667b788591ad23a2c0128f9980a601b242ccf6f00323e2c2fe885923a6216c44a88b51ede00647cd86291f323e7c1ce921b244a3b127cccd6900321b247cc916b845e45aa8e9cd69107a3e7402980191f1617f41e682d709ba3b1415e925890b321647bd4f9b9ad200642e985d51f36474c7c4483d80a62a7a40dc83d103549962128460a4c70ac419752618de2085292fc05100d90b3630a82cca4bb00a42089158a4af014492b525b8ac2057a92ccd6924af0464005806ca4ab020405b5253a3020cba892c57522494946014924f80a601c290ec22d240301b400480b6a3a3072c00c4d699ad200640ea8f7b039a3dbc8e88061239e3b1430f81bd045a38e486382b71876487478b51d180323e2c6b481cd1ede07547bd91d124023b128e8d1d11ad1493615f924b8c3a06ea924c1bf037a0ac411546938ad61a4a8e2c61b2389491e27b91dca48b226443dc8e710f5490e84a8388a4831c242a1923f819e12da91cc20f04a148ae116919aa443018486c43dd8c3e0f727cbcf972407190c9015201857a017488d81b90c32480290dc2bd05f10b363cb87588383017416681c0a41717a490551dd80be0f628e7c2bd218d3e5603e8542953f187490d40738ee22c3a00cca9f1f2a01cc308801907c2473c31b86351f36173c2f086e50dee3e5c7cc8f9f0c0a18f48e28f9d0e021e2c8ee8744a3f7206c2df883d1159236e02f88da899313242a151eb80be13fc1ee51dd89ba0f5a54fcf9500e6184400c83e1153e3dba8a8c61100aa0f6a54fc06107b50a1e3a488a711ad09b6372863280e73e2c039826d1ad2013c71c801907c23e548ee863684db3e2c00c8f9507ce3e2413686131ede07241438f7a84db3e2c00c83e71f123e542f283e10c5e0a1c13648b991c222e2136c073000e3e547c5801907ce3e242f283e1078a0f0c2b188371d1647ac7cd8c3d1ef60a6413686ef0dee3e5c3bf8f9f0ee22a7a553c5dd097a1c8a039cf8b00e600641f082871f120f9c03a8d688fe3237c3f842879f2a00641f086370dca3e643778f970c7a180c37b8f9f187a179431a85c90c1e45447ce8f9b0f160a1c2eb83cb0e89214e03b80ac80e700641f0885300e635a241bc5e5106d214e7c58aa710a547d63e291e38b0e16ca553cf950c263dec00c83e10c6a473c2f28f9b1f120f9c6b492331d160a64136895e906f13548fa406791e620dc18740199f2a019c00c805f1d8a01847b78611080e18dc37b86e51f3e3e648e28f9d054a1e2c553911915d1214e7b781c91ef51d1e30885b480333e548e3801882c708a419740199f2a019c9158d6924723dbc7c5922100ae00e4003800f001a30f461d8f1702523a2c8f18f9b00320bdc17c8279050a0e541ce832f02c6214c7ce8f9f187a08a43a38f9890a725b43d0c1ad12a518ee2e3863082c713e408b875d0b1e05f200ccd690032182c61e8c3b053e0ae416082b31f3a1c0491f82f10732) (q (ReplayFast.packedGroup 6 0x3f262e492369ccf00b40d24dc9872e0cba673ce67209a339c7e4921d039a37227d4c5f32551399e6738fc9243a372473381c51f51399e73392b98bce375294cc03125314ade2c69078a56b1c2c132528b8be600d4945511b80ba446a148c0310be20a440d352b3805e0f0227ec4fd07bd4a6e2f98035078d3ff603e912699d3079c1974ce79cce186490e8dc919d2339c11781bd03760034003929b0dca41340ea81d31ffa3ea415b82b125420cbc0fd92b18c8e079a94dce67045e18649148e67045e18640de8007037648746e48ce919ce4ac482681d503a63ff47d482b705624a6a958d1611ccd4abe06584b6a55b172c2e1873aa557031c14480f2a55300d41e252a789e213ac2a152a589aa44a2448c033112120ee21e886510754a662f3928d8512069a902c5df0759414e37c8636a087108c32550378c2218ca7b0c25905a5399e8298e671ec13c5e37c82509ccf399c8268007240a40dc782846b20853c1637c8eaf882a18da733c007001248746e481cd03a63f247d480311d5e3c1481b84771e2e399a782d21d1b9207547fe81cd1f92473c08f8f049ec3414c90e8dc9253241349468fa9038a073c7e48f611ff94a3690e8dc919d2339c2f381a7034a0d349528f05251a3f240e48ffd03f64a9a946c05d25194a9e9528f0519d2339c13b832f072a0ae417c52a5a43a3724093811f1ffa0a247575299a43a37246748ce7039a07540e98fc91ffa3ea4951806100b24a62951d2a1249217040d381a504ee07ec115832f056e06e2950c2050506068294fc611080e18d294ec61f03794a6e0d381a505063e5e0fd832e9ec33e5c7b08f04a53340dc23b8e669ec3048c7b042118506084294bc34f02b921e643e8878a52b17c40d3529384b20de416952918b820f6a947c5e70349084610881a08dc31834370528d8c26179c945c1bf037a069c84381a4a51317cc0d352878df218ca942c5f303494a0e10381a4a43b487473380750812105c81b846d208549c602a921aa4cf1b04314523180aa48c290ec04f00da48747e48075009e00240138fa9038e41342058419206e410c23580b7046a414a90ec04f243938fe014841300e138de1a7856b02c1134611a80b688cb08d48cd445f88be14ac23244c984762372234c4d109910006000805308d238fc86c8e369c7f0004029801911be38fa916c5d51c8246f287ac61d21e9080e10186431d85475e2cf882d113145060639106a16b09641494f938c3a06f27c7c26109593e1e0f285cc9e2b03440094ec5916218a226cc4d9078d0ba6174895e9d8701ec0f34e41a16a18a2234c0190002014c46f885908d138f630a91409c6b42b48b04e0d8c1a178436d86309bd710c48a94dd58dca45825c2c5e10c6121de24789a2800301d420d8000817f12144d1400180ea006442c80011c6238ec71b92671d8a104471a83e1017d03ee1be832e817f175405f91bd1baa03ec457915d079a22840288e0d01fe0404494922d12d903ee93e86291c7a1b0436a81cb041e39043cc8e32817f2e145c190c9116218a471f86c10daa072c7208e33073a4a1417d8251210e0be2000c85900ea0064208927108da499c1f08f8d1f0e072c7bc800107c201142348f151d86175405f899d020203ec8eb8deb250622bc45986bb10ee06bc10b92851f261b5424984290862046c1078f8ea50b0e74373824ea50749f43148f8f0d821b541078f930f330e7412840bf832616647c9839d12f500067c38f8d0baa01149338051114237ac03b91bd003a212c86480bf08d21fc44588001015a18a48d09103042e1b0436a82b901763e4c3cc9078a503157c3bf40bf808a059c0558115022e02fc14f88198fc220640d7527f8ffa417a93ec5d10da218a293dc2b3023149e630b83dea4ef0e0c93ac58f20f149ce2ae845aa4e311b47b651d7808a01dc00e91d6a4df038c06851bd803a46f2936c31105b149ae2f283c2a4d314cc2d952678bfe182c7c6525b8c1e18d292cc34902c148ee1ba8176a45b0dec0bb522580fa027a911c25b01a11b86370862ea3fb179413651eb8c1e48ea8edc56b02bd475e8eb91bca14f00742fe91bd1d1347941e64c398a72117261bc877109d30ce2c4817891e722bc314489189b21af2237c05507b111a623688f28437163c0bf414f884a020a0a6cc351872150a061c379214d0006236846908de3e346198c371bd63e1c7448f6d00ee46f4022884b109e00143f887ef018a030c00080ad029e053410c821b1121475e002884aa3a701f42239126a37b10cc8a951b38bd60f0a8d4c6e10c6d453e37b863684931b9c1245141a15e1d62851c37b2127162483c5089869e46327c8c56102bd38fe236846b1c7d23ce2388f9091cf15742d948df845e237630c81bc91b315342cf48d58c2a475a465c5e911a9230e09f91b2915b062c8de4847827e211a455c341211122a602c80709143008c036489f809e01b2136c60d04d922563b1914091271d9c8a747858f0a44da21dc4830875055609d815482d704f40b54171827a05c2447c56b21451de63b1877882af04ec0ab4159827605620a8c13b02a1054e09d815282e704f40b9416f827a05ba0b6c13d02d921261bf90928f1f1d943c747958eca1e523c8c7650f211e363b2878c8eeb1d8c3ba47778ec61dda3c9c7650f2520464248810900b2124402488d9142) (ReplayFast.packedGroup 6 0x16405e4ba9907a1bcc37886ef175131b609f814127d204fc0a09382975314bc29b85b3198233745d48c11039a300a5d4c13f02822ea46658c6c99bb14bc29b85b3027e050459e8b55164a332e2cc8cc7924a06044874cc1809e42ca636ccdd039a31b25d4ccb9039a316a5cbc9a1171f26ac3da897a96db15641a1877696b341cc1c6483d8de61b7c29b831f0a5e1bc43d28b8f16b2332c2d98b6d181e2e5c6608329027e0c7c0a0883d047a316c9f2821d27ce240a41ec143027e0514029883d0026331c012878b177e052448b4b59971e1bc436f8329063e2ea411e805327c6425c5ac8143028a004c0128b7796ee04fc2388cf1179616648be4ba98dbe0c7c29b86f10f4a193416d82470cfe19f45d49097970211c460b4ba9827e14dc29781410b66425c5d4859927d64f9284bc13f0282425c9f293e7015623fa5c9ccad17254fb6605846b182d4a76030929c971f1b7c16d8329063e4fb4120823d27e22d6636f85410a5e2d645cb8b9327f211745c78433131d4fc636f93f116da2dde2388b76a7e31b7c37793f127ee456c9fc8cad88e211b465653f980c2187c1fd83daa7ef04fc83053f5988a074c66953f1967a4fc465c53f383a600629f8c541027e14bc0e980190bda069401a845d20c3418448953ed8de21bbc32682470cfe19f4104831f0a6e1e9484b93ed01562c649f7cb9b03a62e0a9f6c31f0a6e1e940a0892b124224b43d786a319e12e4e2a085370a5e14f45cb8ba308d62e4a84bc13f0282251c481891b12ae252c4aa833503060d842ab87af212d4fae9f3890ea7d34f9c47f818b121d4f9e0c8818312494f960a0813f124224244a38977030a02ac5c051e9828604fc8f453e38a6e14bc2d953e18306244a9efc617242d4f762178838966b2cd45a05383a70625da90ac63f24294f6e0a181450052004a9ecc143027e00c414480eca7a310349e853d78c2618c29eac60d0d692cd659c83e516694f4e044892ea7a3134c1df53cf8b961a429e6c04107994f2e31f9170a793050c0a084f702294f1e2f5840d089a0f0a9e2c143028a004a9e1c78b15b54f062e38690a77f10dc1f983aca77b0af48e553bb8aee4e1282ed05d277313d416953b786c20e320b6c0ff02d94ed649481811225224e2b2835111254ece30f806125154ec614581a2a75f02240ab53ad8cd619dc2e653ab89061524044815725a64e6284bd0970eed4ea63b693a78c8a150a9d2c567010201e42a1831923194e8e2a692e0a7432314015936aa73f041c0868012a73b15d43b2813b0a9a20b29cdc501095614429ccc54926614e5e33a86690b994e56394872f0b994e4e1bd858d021e05ea9c8c5c90b821cea9c7c37b021605da9c6d0c30b414e2e40385a2a71317bc44883c5270f025c0b2538582e207e6403859e83eb07e418081f4a70724240c28920a0470dd41c187d8a01b40346d983e720454e061f183f11b114dfe3208426a6fb0d5c3c1537b89da150a9bcc4a709814cde2aa92cf266d4d2e1b7934aa66b15b499a536b8ada4daa7d0cd6d1f4207347b953778be206a2215c523085612fa9bac58b0f4522562a492f711294dce2538838a6e31f149b7c6af26db0e043d2536b86ae0582228c357118a114407a536981561a8c11153538abe4d4a9b3c825043d4d9625980d0a6c70dcc125536184a60cba9afc34b21954d7602c81b8a65b02240fb48e9a65a23a29adc36f0b061e4a9acc3770f860e7a9abc58b21dd4d562f681a49057088c415847ca5ff034c97f504d8f9e1e0c86585e9209a1a329a9c7cf21954d462aa8776a69f032c9a6c70d096d4d2e8378172a3c71f248f153499052088a9a3c05d03714d162f681a29053203c4145343835a087a9a0c4990aba47d299fc43d0a3e166a99ec19503e60c34139533b86920e7a99cc1d903ed4cde32e85550ef14cd61ab90caa667155444a5331884210f2997c5850b65487e2f4921ea65b21f4260532b8362468a3f0c7e111154ca633c866d0b994c9e1b18790a61315fc9845325867a1c6c3ba488391061392985c35526154c8e2c0836f26114c8634d8792a63f096414b531d8a66118298dc5eb07894c662af87828873108421c50b1867a42c43ba5317906a202a985c55f26154c5630c81baa62715840b053118c2a03c2987d06d0f254c36402887ea6171f2c97c53098d321e4a983c581015605ca982c3470f864c0e462856d041e432a980c2450fa54bfe3898296855306b415452fd884211f297dc6570ee54b2e2e292caa5f319f486552f791da22342cd46d98db21e4a97acb4f02462fe2979d0e908f94bc61b7879125df41bc0b852ed8c360f5a975c57f084221c2974d0cb0c9a10f2973c7090e754b963518792a5c71d0c58152e181ae0552858d0b104e921c63c9887108f94b7e0428158a5bb03a40b052db90ce23ea96cc56124b14b5e3a18790a5ab184c0dd482b905621ca969c8651001220e44188faa5a317c40d152cf91d6219421e47f78ffa1fda966c5e90e6e4b2e2e58688a593135c39c52c780620682962c0f70e7e0b4a961c5e703453b2e2b090be9a6b15848c640499d960124026804b1a6901267658d79009234ea765c03d007e010476552c18bce4afe01381a4a0f7015c83d52bd8192099295dc1a90136000a954c5870f4548de02d884ca43b1b8c31944c980b21322826c5cb0e75)))) (q (q (ReplayFast.packedGroup 6 0x4fc7828b3516824f1c9fb80330c4e2c548d28b1c96c307540e48c5e953f07440ea8b2890272d040e78c3e84db01d41368b4510262a7c5b0841b16ed2a7e2048b4504da45ac0298b6524222a7a5b2c145028208b40594a9f88160744319cb9b194a11dc669440b8a8214dc297853d029a2e0c23b8c4484db204c136840b153e18cc4c14a9f80a64f6c18f832516fa431c86c84f7277118ce204916b190a31d454f822d0c652a7e029916b190a05140a080b30c6711dc5c5440ba2d617843778613119e18cc5c58419081632b463c426d902605140a0826d20ea2e2a136c813168a2d8463e8c51153e0ca40a1813f063e05140538b8700a22dfc1078b6504da08f4642821d120605240098025176d09b62f0841b04d92dfe3778329063e2dfc1254b87953e204c5f28169064a0c7c16780a710262d145b08c7d18a20ca418f8141123e06b448d8b7f9c1a08f25becc7d18ea0f946384b5f8bda084c0d24a9f96be2a7c9088c02953f204c60381c3153d2dde61f81c318bd2d865b081d10396309a5b0cc2b038e31425afc813180e30440e88a9f968a3002409c813028605045a28b5f153e2f7c028811502260b0415e88a11896309c5b08b77153230fc5e38019279213742a085370a5e14f40a683e9009a49748538c2e96ef14dc29786f30de21b7c00c8c4d0b663e2c622878b0b322c3254fcb5f102614dc297814502822dfc4508bb10de61bc436f86ef107a16cc5be8243153e2e7c03680b3182a00945bb8b8696ff204c027805300aa01445bf8be117d6071c5f68e0d08ee2fd25d8cb4510262a645be8bbf153e0af46048075082e30548598bb09813204c54c8b7d27922a7e29b853d17da071c5f08a9f1bda14025dfc1430a6e14f40a0811317da071c5f08a9f218e14025bec143028204545f681c717c245ac5fa90d917d62efc0dc822d16f92efe8b58bf517d62efc7458b7c977f2fac5fa8145028206cc0598b7d88ee2dfa5afcb451026050c0a08bdd00a2044c15e8c0118861bbc54c4b45804e239254cc41b0c6d204e63180150052009c0118025168a170c2e38a9903d219b4339867116fa2d7c6008c090bbe2f1c6078433177e066440990f7240a46f41f0863318212efe5d7826704de4b3460d4a9998c62df4631800700462d1431f85c7004a009c0148bc7177e1504297845d0d1e0c5c192853d16be30046048baf181e10cc60b877b0536136c54c8c1a982f305c61186cd15d92efe377883d048630040de8c42968b318c0038023028a05045a28b7d178e2efc36f883d0486302e60780b3212d2efe2a080290a5e008c0128bc708ba009c18b832519020e7434782fb0ef60a6a5becb7d00e92eee37785e10d192ece37785e1206d2df60038025023a102420b8bbb21662efc2368b7c968b318c0038025004e01d462b8c0b047e06f4636811d1766106c5a24c6d80ea300420d8c42981701d40038023004a009c0148c6d0812105c60590b3181e11b45c04c6d907a150418b832518da435c64b4c5798c6008c013800718ae20f46544c5780ea08fc2048141028a02cc03a841b082e315c8b58cbd27da303a65ec13f02824ed2654c5c100ea318c0118029049e32a4344841722b532a66318025004e03dc18b8537063e14bc19282fb05f20a6c39881b30ef60b648dd87570a15325e64b85e922e9325e18b83250d1245d49ca82fa98c7318c0364c81862e14bc347868d0bd21e0a631c89f178e015402988e5238e315e6318c1517632e1c2368bb118ad2e1e5cd81c7170d318e29b85410a5e14f400c814d08da2e0a621cc03038e304260acc5b038e32e25f8c6150d712f1e20b8074976332940e38c34968b2f0c0e38bb091cb08249aa45b5982a32f42da88e516892e7e9de925e91cb239462185b5182a32f420a93e491cb305465e85b511ca105466748e58b6a305465e88e5168b105c5a248e58b6a305465e88e5080232a2472c62319ba075464093d9178e2394670847727c5239646f805d023e2fc22dacc15197a43fc4c185b5173e016c02788e48b6b260c87f8c15197a16d45f8805100be23965a28ca907da3c1466745b5a7f6239407b90ff014e01940318c63192e305465e8cdd0c221be42da48e59306318c64b90ff00c2014c6548b4507da333c2f2861311c9318e4c190ff000e4fac5a283f307ce333c65493e718c64fc43088c15197a179c94353eba1fe015465483e5238e333a87fd3eb199e43fc64b898307e64fee03a8b44a1ff050c0a28013028a050c87f8c4327d6333c01481d316894f462f793d0a7f30fcc4c153f7805e113c8c453f1838a310a9f5cc151e0a32f29f4c3e713054f9e0a1814500c2004a9c1c023013d45f611a80b89983150409f852f028a028c04e802f08b530568be8b9f182a02f46314c1599822d140d581c919ba32049c19299178e33045a2812918294e0e6608b4518864e0c9f2c1d3199d4f8e5cf80bd845a02f29c1cc4319822d148be8b9f119e07146314cc1a2fa33045cf517d828605149c18b4527c6318c238846d19c232a430b805507b6102c6678013004e45f254cc26f097a2a629c1d38327c74f8c117929d08da32a29c1d38318c54f8e2388ce0a70733740e28c430bce11c46ea8ce0a2fb071c6214cf18b0605c266ecc63039a333a5d4cc37075902f60a28141017920f60a28141107a2ea4665c22d017b) (ReplayFast.packedGroup 6 0x312c447816110921a4c990c0df00254c0e211842503cd4bfe0f1823c998314bc2a08cc108c138767a78019038e3c8270dce1d1c36071c71352d782c24b5c8c64f879f0e0cba978c02d251d4b8601691aca5bb01640df52d780560282966d18d02c200ac8cc52bba12a0e4295ac25d065d17d639985f4a50f17142e0875e9f3b3e7414d4b5996b2451a942c17b20f2015c05b5283a0e60e2293dc34d04ee3e5a91ac02f078d48ae0088118a44f12847ac520f80a606e2902c3b308b547a613b832ea3b31ee458451cf8b1e0e0c3d351af81d205928d2c6b30b9945b63a785cc9813159c604515183c2410a8a4c7ed071944ce3589042a24b1fb41c750ff86f60cba87ac02d2505436e1a78c4aa1b3040c2be816ea16714e422d50a7869a03a404d8164a12f195c9a8505d876a17d281bc2ef07213e7619182149d5f1c544534e8b842a07741274e0d83ee10f46f6c867104133861a7816099bb1aa435685cc99a700ac95d4ccf8eca4492615c5691855309e3d88c26997b04fc9d2442b8a2e10aa656c33f27551a4e004869297c317bc5f04ca986da4c8264bc571211d2e0e2fc8b82990b120c9cc4c81831e4e8a0b6c57d02d931f62c192f098f30d549814c7586764b82638c0cd24f531b619f8c148f23160c3c84bed86d22fb25cdc3431735318e02c922a98bf00849024c5b8be24ec262bc551264931461a59358989b007c91a44fd8c2e13f2625c56725b9311627c90f4842300b410842d780960b5a621c3752125223e09f888e9093050442442138bda084a5c3c281170d13662f784d8987f00d49424c3b86964d4a61ac56d26f90f7603083dc985f00d48d74c2b8ece113421f916d2195309e99191230725305e2a4848f0b4130562ab93ae9823155c92193ae981746349d080a0981305848c6807921bd300e07381648f230dbc3c84c01868615643fe907702aa4bfc40a4bf58aa203641a1815497db15ec96b4beb8b0e0df43d14be586660e225f0c3bf0ad64e225efc7b50aea167a5eec7c721dd2efe07e8f9c91b315c446c4bb38f7a122c5d94bbba26605ba5dbc57d01fe05ba5d9c1930b452ec62c487d10b652eae2cf91230f212e7e2c783830f452e6e2ac815697271a1c07a4b8b87021abc85b44538b021e8c3cf835b0d2a4bcc0b8421b8706086a150c30d06ba0e24150821e842700b410981a8855f11142298542855b0abc18282ac8d4b18f43524b8781924ad226cc03309b12e0e2e88c3a96ff104c8a84b7d81fe04045054b2d828605145964b778dbe4f7a5afc4f50eb92d262f491d8967b16c43e94b39830206244874b3181b603644824b2d805a004a594c5d507590fe61fc8b1896431edc86d87769633113487c4b15805a2d7a409c0bd0b6918ee1ce87d48c6730040e28c02881700d4472432991a21c8a136c6c915ed02f613685410a5e102c19486330bda2394104802d006a117431d8a9f017a204a54fcb2116822cb40e58b309027102c31988e5000e0ca413688df10262d2458a8a9f18f2075465c4b15990a07546694a9f88e22e6c0ea8b8a902717b458a4633865209b4319881316622a7c9088b40902709b41948633102648445c3481384da0ca4319921110252c5637793d68c672c545948b2d03862cc2194c40b04da150418f852f064a050458c86330bc21bbc94f92270c6e18c4706840f0b92171c3098b39041e11743448329278a2cf405c8057047e0b6417c4b3d96ee2d22194c329062e0c7c2978007006e42cc906823d0f060e741274b398bc2383437786310c2618dc2078329027e0c7c0a281410c76092c8ad823d013a001c8c14b1984da15040a183170a5e05140a085ed11ca0824018802d2762001c01a81a308ba1e643c1868f0dbe20f412182f10226455460547998de21e62319caa7017a18cc46f8b4927ea4fbc2388b7c8c672a9c0308633167a2ce42368b188c674fbc319846d16fb00640e98cb896ef2e4c00c81c518b518ee377863b17752d8601991e896932cf458c847116912a9e5bf8b7716811f8e3f18aa68c6732940e98c34881709b42058b2508161bcc0a181410c6617b447282090062001c0d1825116c20bc45d7811316cb047c5ee4b619d5e2cd660381d518212c865b08b7c8c67102c7828632962b2c540e781c9184d2c5662881c5185518ce60081d31821102e58a841516422e0c205800700ba239431981d302462f7a319c12317d9102e5c18b21162a100420a8b6511be2cd420581d30c652e1e63e81d31855204e0ea8812966b1bcc0a18317063e0c940a085ed11ca08240188b350346094414b839f2292141408a8baa97072c8458a84150de62dfc4728b83000e2cd25c1c415025e2df25bfcb7f18be071461f4b7f839a074c6134b7d98fa07346284b35841209442f681a311ca00c40a1814105e2044c5d54b21962a1054379826d028605045a08b21165a072c0e38b31165217b4472820927b2001c0d1825105e2044c8aa4b21962a09b40a08b3500b2017458c920f16412cd62008b3916ca237c58c847716912c56136831f064a2c545d98b1d16822df459a8b3103962cb430f90c720ba0f725bec26d000e01844728b77965a071c5944b3593062ecc1368b410c4e1bcc194831f109a42cc58c8b35165a08f40e3824b04122ca259ac141239e2c840b48a30963b01ac4c14b15930601ac4c186f304da)) (q (ReplayFast.packedGroup 6 0x53fe004801101e553f69b593a101e509a640e87dd04d207ca5c9c35517254aee17592bb18e953ee16e9282a9f30d5419754f18ac6118ca788460a9ef17bc39d54f58bda1a2285cc33b21725372988d311219553ce008800f016d53c61d984a2a9df0b8415553118ce24c42a0cc0d304e145261b7941884c30984168427384aa09ca388c363229101be202806e896b12d438854ed89463d62833c33520cd53ae008800b013d42c638d855101b642c23bcc64d0e261de2a74c33d212d539ea6e88f118ad094e175909518e906ae1868253035542e606e90b8a32704048c954e584be0b4aa43c67b0efd04ce07f8132a8d708d48e74dd3814602e46e9466786fa199a9f5c6110b9930561bd946a961b4ce49f58c148553521c3ff423984722c32110c30501ee0aa411141ab85a206ac110519386d21d0c8c98beca9c7179c0d34e39844a38e29d8c497276153860e78e3aa9bf1b9405254dd8676154c06e8154a9b70d741c650d986ce4362a6cc3692611535e0668264a9ab074c7fb5289806a4a22418c7ff106209c285cd0b904e95166005800f00d94a5601692949e57516479554d3805a00ac149472586a24ac41cf4721a41231b22dcc7250b721c82a68c3632611469635891a4a847531ca1180a0a99f186435a41f7866607daa66d18300b6013c20e54cb800e03baa3cc35128f21e1aa64d14d2941531e0068007014153162c1836f02dd530e1a887310aca1e1aa60c023249d33c61b78cf0a97b52f493b54bf8ac6118c29c84daa97b08d405254bb8052117aa5cd4a1004e0a4aa5bc3e118bd50661c69073283152d65ab86cf168d52ce30a92ff002536160e58d8482c705043b48163014952c65a78771168d52be0f18091029d52b61ae8388a95702840b254a98bce178c14c54a78b96171c3af54a58c3a1d7a8a4d1490f25528e2c587a6a8ff0d3c8d780e928fd4c5e98b82a6a5df4d6c1b7858325dd5286149947d0349527e2f6868aa40f1db4903549d8bc218c4a4dc5c70d15042e08581050025526620a84a2a56b1dac95a51d9805600b414c4acda3b22b3287dc56321f535366ab8d4d038e352aa4bc007016d5196004806ca563519461a4b0d80fe4ac2585cb0d161552564508023001a0272a49c56d266a4c4431f80a4a92319343c0548f8ad203d43379310a70f15ac1a79386961b2c343d78acca91b12cc2a1548b86660e3aa44c80b290f1fe40995485a1b64c861a7813f0ad6223c349932119c1520e2bd94818e862fb42538101110551fea3e8e6705254b162c1836f20e241b4962547d852617c414b547b884220aa87fc25921fd35f60ec8d7ca8f30a542f69398a8ef009407754758ad219ec3c35473a7d607da089c057022507c60ec81f0a8e314b429f845aa8df0db434d8222a8db0dd483c546b8b1a043c0bf54698eaa3d826bec69d269135de3f588fa9ac735dc6b181d11af9519e1a287c7073d50d6a1a8d4f1e3e07347955465851a4daa84ad0950719518e2538bbb8afa2eea3fbc7f70271516e2a9945aa83f2284011941ea8c3497c450805305b121c62bf8870a8bf15b4462820f0f0d22ce45d88b2a8bb154c19a945b81b20552a2cc1c71e3d515e1038292a6232e7c98880a4a8ab0dd41cf54538c321ada09bc1371015420e1a19082a8070dbc2c1940326b551462968ce09b4f0f946d3544f84b20b3a09bc7f9026d51360bd805720f1512e1a680e5012a0572a24c06d114200940ae54478a6205ea8cdd19b02ed51168b086310c1e1e9aa21c02300dd5056a0a8d84a88318f445d8662a14f159c8534d159a2234540e88d18a87f323466f81d516ad50f659a8b24a877472c92f54398afa0dbc5f68103280550dea1b81cf03923c42a1bcd4d0386352aa1ad435039607246ab54359e4607546a6427d84fa0cbaa19c25b065d48060279200a8633edc6c281cf1eed50be0e88f10a85b0d340cd80e5052550ae0288118a8530ddc1cf542780ba237aa12d315249642daa11c00b023150860298f92a83f003404f535387024d4aa0ec37f2109506e07e82aaa35f159c8d754198b06451aa0bc555086a1dda479c7df11e550566ba81c71b89504e1ae82e5071947668ec8b0aa823504408c50e58b1e0e0c872541184b6031c1495197866e1dd2333c7550f4d19968cb8c248b6f199c2db8664a81f1ecc584540d86020e22a05c4a31c494d4e35986b126a5502630e91cea80f0c7410a54058cf603d2972c57f25c945268a488fca80741bc0b752c58f224b140b754018a5214e423153ff981e421a9fec6af01494fee21b8fcca63b149c98e53f78eda078419753f5809e01c29a8c09b26a149d61c180a724e94fc61f68fe4843f20cc41281ad05c6087a9f7c14304b642129d1c0b127454e1e0729386a7db020423053eb903e2002154c0a70435087e154830d043d4f9e38087e2a7cb41e403c9284a7c70d3433c819d04294f7e02e81bca7b701fc94253d98e6a0a5a862d0c50cc54f2606f80e500254ef62b19204a7630ecc22f53afa73e05ea9d5c42525094396872805924e948a62e09228a47b00ac91e53a586460c5414a53a3815e004a848c17b2122046212ec25d0e211f8e3f18c4ca7330a5414b9389806206929bec463081a11829acc25b00254d4e842825d0b994d26879836b26914d462b58164a64b2c5414d516d8ea645b2625c56b069e) (q (ReplayFast.packedGroup 6 0xb41039198ac431bccb0c53bf8be61dac3b3961c802f005c2e893beac3f10dc1d6561d89a61cd2b0dcc5d18aa31641fc8c64ac331db43b38209293d585e1f683f3191d4f869f0897aac2b2abc1728aceac27584c1f483ef191d584e65183e51921584663b804d18a5583e30b86beac1b17043ac560b8eda1dac2f985ccac1317f42ff8c58ac0f329c64a83e7168532762ea85d3193958167d4849525352ea621885d91752124aaf7c34b2bdd47a602991e8ac0716b49534b21891e195c5905601ac02269432e898cac03196c32c8990abff0d240ae4c398ac630e426d4249873a0922788cd4d03a60734788421986c20cc412a8389043220faafec0d90552516a667c69b199d57ee1b08577227d35f60558d7caa970d0432c8b20a6a71da49a94f7d86f23df2841c0d9031e420c86188d8a8ab16241ba817aa2bf177c8af5431805a081c0d285c127bd4a561459294a64f0d3484293f70d7122fea1881c9038635d21d8c3b1117d4bc61038c3ea2f3081c9784f1f8c1645e2789cf131e3e07146a741998042066287bd54b264d3dfe0e18d7a9ee751541a3824a9adb3dcc6b68d8f038635fa7b9cf7f039e07247b94f7f9efe07147d843b1a1ee0ec28afd15f0761532e00794caabf3054cafbd0c30b3957d61a587808e3f180438f55f38a8e15c49bc92450b394ebe1ba93aeabe303f41b381f8abdf1f3c3c155ed8ac20592af5d083241205ba8c9c255232557a62a68912abcf19ec3df877eabcb0d2c3e69404abc718441eb55e18cde410aaefc6810e5a1e1aaeec0ab25e5576e3e18f8a91d3315c38d88e8abb30cec0aa4e3380b2445268acd151c65575e46b8748a8bf0d54a2f540f8f6a503a349c13f0d2557160c395c4aa6f0d9ca9b52e586925152899c1e5226532061b692e4896b0cec640426384c612d227ec05f09f941362af904ca67b0ce499e4b218a962c82a28c13f051251447b555cd866a5732987c575261e167aaeac29511220a4aae9c3410ee9574600880eeab9f0c4416955cda12a055aae5c5ef078d57262698296ab8f15d42bb892c91e323c499955c586c22edaae1c05d234157069998934929f253c48d55bf801a001c04e55bd9f5e1682addc61f0b9956e6a63918ca46b115c91a55b783a607147dd55b59f3a0f02ad9c575227d55d6aba84daab630d443c3554baa9623ea987d30f112d56be18d8311052956b689d8390ab57004400580a0ab5310dc6f155a7819603baad2c56d0f0d568e20e83b50b99568694d841cab3f0d8c667559d80fe0cba12dc00b04b6038ca5051af869e46ba59cc593167149be257926ea1ff050487f559b8cfa530aacccfa9040e117aacbd3c902c1565619a8156ab2717b434855919f52117aac7c61f275956362a485471311562e7948f4f03aa3552a9fd53f1231562687c83bf225217bc14c4c0b8ada231403c8c0aab0f178c2f38294ab0b17941e255838a96151c56155818e862b22abfc335066626eaabecc0112553e7601a8f9c96732ce40c788fe98230cfc608557b86a24e543c34bab8aea2eaaabcd2b50e694f3e2e293ceaaef0d3c9ac93c9052d55ceab98918aaeb43e414c557391fe31b4491526f84b649baab8c5ed257d4f062e093c0929f251486c894e93b3152c2a6854913b13cae7958f12aadf473c1c18f9b02f555b614c8297069a06924f0c54b0a9a151c4f053fba7f63f9aab5cabb2ad3294463689d0aacf1ff463655658312064c0c789aeaac717ac1df52358bd648d2ab0c31b06220a6aaa0d5411435557e02a91e9804e01c27d7c80702dd07e62bb81f902dd3df68b687a69ee3009c9fa4f6b850647a207dc76904b203ea6b1cf711efa3dac0e381d31ac53df67b881d50396358a7b5cd65039a3daa7b8cf711efa070c0e78d629efb3ebc0e28d8c9ee33df47b881c91ad555760c9955b831e2422aacc4f902f5555e2f787349f3b0d3401780331f39555619183150535554e2e484b6aaa3152c2a48af0aa9f41c48a3554da6b20cbaaa5c88d0b4155264528390aa8f17242e08734aa8b06b47d655438aee0d842d0880702e155061718a0aaa7f4ccc495553d8a9615242a38aeaaa7706240c98920a70b15dc1b09384a8fb0a5c38393d9a8fa4f62a9cc333066e24fa915c00d24554cde32e8341266d08661b5813d043154de2be810302e545260c39148961b022432d8b0caa6b0bdc1cf553386d62eda089c141022605fa90fcc35243e4cd2a98cc3f268a46fc22f552f8aca450c3c14219a0e220cc033816b04320a9a855d0ab0eed54b68df92c702b954ae2b680f0a8370d9ca0d47378be21cdaa94c5672319549e02b8114a957004400594aa8227546419740b38166044aa49c357292554968f3815caa330b1ca8c5523973e0d24a2a83830b1e05eca90c2c105ed519602794650169525e0049496aa3f002400380b4aa3b009c03654e18b161e92059c011001e02ca725c1c30031345668a81d529c138ce7198e4b03a63452a8dd4bd049d4db62c5936caa3303343b053af8b1a4eba9a8c35326a1300e2b38353012a300aa8bc1c71b654d8e9b1839eaa2b4b449a28780aa270214462551184aa42e2a87c33104e9543619b8776aa1700bc8cc55098962150aa83c61b22c54eae29993aaaa0b036c9bc541b901620d4a0d47dd83b20ce43ee541b84aa0b84a0d5503882e48caa80c2e104e9) (ReplayFast.packedGroup 6 0xc843b3876915ca2b8c3d78771156a336439b839e95eb1c540de8af519362fdc663d62119c52fde2ea8607007a0c843678629116222bc864915d05ae2fdc5bd8b4b279a006c00b84dd075a2de4214802d040e094405091bf01464cec178922a981b1db43b494ce95eb181c01e876d0ed202ec85686b5042e186457a88af181a31542ea86290d9e58846324c0d8c0e00f445386290d9e07345e385be95eb2bd4453c5d50ba2229a57ac03d22ba0b5c35d8607181a01340e581cd035e3c7c3a18bc70a7e14b43b38769166e2cccb1090f50e6e2d1c2318b17296210dc57a4c0d807a31545f18b7b165e588487a8c6516c61b3c720801696f7009c20b91588e2b06f44878cdf19e63284b108ceb0ed242b401e871521ea2dec21b8b291096457416b8bff181a331ca138c6e998f073492f8b56981b1db43b5802722e22d5c0e68c6e8e2b005400e81a5040e2dea0dec715167a06f436186c92c4233aa0dec90f037a170438a8b3d007a1da4606873716222b843c58417287d3036303890f007a1da464e8b1115c218a43c58417116250fc8648bf317b733dc650962f17b52fce018928c95bb1c043ef48f3990607545a34715921e2cf466f87150f161b1456e41bd8eda1dac0de85cc8e2b588466841bd921e17b40de87150d861b1459e8cde8e2b243c66886c9167a33aa0dec90f0be217b42e78607007a0c6429681bd19a232646728629116222bc864915d2c5e0b5c23b8bc917e62e8401880c700ae004c03c8b75003a0ebc25c918d229906f631e890f0be2173c303803d037a2cf43b3876915c22c3c58885050f162bdc66f8cf70e2a23ca59ec7670ed22cf20dec5f10b9e243c01e87670ed206f456e878b167a337a56ec769162106f631e86070ed218a4457915d11820b5c23b87df0e022fe45d3805715ba1d0457286a5082e085c5a781bd163307346344add95ba4f3420b8b4e94ef1db43b585cc921f105437c8a77093d1bb634e86a315c90aee3c58b4a807b0aec1f086ed21f200f44878f0516320fac1f38c9096332cfc1f18b36807b0aec1f086ed21f200f44878b3b191e0fc47828ca28ddb243c1f08b19187e18dc10386ec963329dc4874a7b8c1a487253bc45b0a7e14b4b10917908c5116e29f852d08ba2c5422d46ed8a7e14b453b8c3f08ba1bb42314a778a7e14b433f86f908c1243e48782bb007a0f84b038b431f5213545e289258252304a487c03d0576249461f83e121f24a247d490a70c4a113c58c8767121e29dc58b84d309aa16c458f8b57164e0524a5889ea94ef0fb426a8bbd02523032492d61716760f9459b490f807a0aec4878c0d07da2c9a487c03d057618941f0890f124a09142514925807a0aec312853f0a6a0c842968c3f124a588423192e120f225de59c8cc6924b0f8418c852d02c254b40748510921f0c6429a83210a5a23340b09063231a223c048952d01be004ca26953b12ee061c49248cdaaba25dc0c6890e8c4b459c59f83ed19450fe645e90f8853b329c64a83e3197500f61f0803d2abe0a7201ec03d0c120f843128c9521f23ea420588bd19a20fe42eb84d319b122f629f852d08164bc423043f98c4a182401e8c950be60f84b05861719aa0fe4668863d0a6a14b43b6853f065a541c66d8fa9097217dc944826709a6336438087230fbe2332312c03d07c20fd4312862703aa073419490e318a90ca61e4876d0a7e0cb429a852d006a30fc2f992892c1643e47d481e92b76541c1338617085212e4b0d8c5318d6319c89691cd18d222f438083288cc718f4361866291af102c65f4625807a0f241f085d10c4a3244453d621193118967d484d32c510a763048b430c4a00f459b85f32c16185c5a585350a5a1db429f832d2a0e2d4c1f08fa90972582c2fb928904ce134c5a787010e4623343ef863d08162d1a01ec76d065614fc3b5832d0a6a0c842968769064e00f42ea83f3053a56eca8385cd0bee185c453803900be016c02a83d516460b6411e8b1b165e2d4c5a582a5043a29dc53d81af0d3e1d048fd48a7807a0fcc14e95bb07c20fbcaaf8b2f0ed61db42e68617169614d4296853f065a541c5a98b3f0bee175484e83d91646137415281cb16661cdc5a787010e92235c453863d0b7f58845a3429d807a0fbc1f983e1053a557c59f429d8be217b42e085d5053a4a4401c805f00c201545918b2f168e2d3c58d85ff2c722d2c31e821d0b7e58b45a945bf8e020a942df8745903606ba01ec609007a2d0c1f0955e8c13179c9f5403d87e20f8465d93b90e6e58b466c8cdb0bba1c0484e8bef007a58d48638c61054a1824b1c8cd52c6e016c1ec84dd0e6e33642ee83a1065614fc190852d0e8a586424f8463005a081c8d6945105ed1d1638086fb0de6337c668878b0c7a1d12b1cc76d0ed2185c37486b4ac6f2e74630832b06421da466a823d043a06bc53d88170d3e229ab1ad62d06420c9c87182d8a7730f8484e8c7f06420c9c9dc81c918c14ee686393b907b937ae00d8deaab771db43b595ba9d5f22e4757865e8ca3194445355c99f521354ae456338ed61da4b18c61d0eb14aae01892aaac5b1dac3b4962cac5f0f94626562d8c3613d43ac562b8baa0fcc90c56298ba2174c6728cc507f232cab07c76d0ed2583ab13c80502a51cde3b5876705161cda9a5c5832695589627c8758a7d71db43b593eaac47))))) (q (q (q (ReplayFast.packedGroup 6 0x17b43488b790866243c66a8a578bfa48b2487c76b265218ac56b48f3916a11ac376803d0bb210c44798b4b00360eb486488b1121e006c360803d0dee33cc5d485991831243e66a85fd24f923ce235853f0a6a14b429d881708da2e8a45ac46b002e1bb422d88b519aa179c4538ce30862176401e90f516f20074328884f0fde23cc5a5846d174a233c63381c9190e4a645e68129183123ce2f390f516f214fc29a852d0a764b040f488f31746023603b808c91e7106c7b848b58dda11ac00b845b114e338c21886d11319229e3b6876729e9216e12287d68ddb005c64886ed10b632542f388798eda1dac35b47458eda1d9c3a2485b802e3244235846d19362e442648c55039a2cdc40bc027113d1d162f682090d211bb62358c9a8d6f18342e64651803a587a0dec2070235012e253887926f10126218843317922c545ae4017870e295c20b804b037a174c2fe8049121e00f43b3943f2c4223cc3b886cf0c522c3c458849721922bc400b8b33166e072c5978429086e2c5c1038c63298e2c6c46f84771695005e02581bd0ba6012401e81d5039a31cc629801b002e0eb45b38429040e318ca638b8d11be11dc64343af8ece1da437d87d2837b06f44878cdb009200f43b58769075e17043ac84f917de194457a8b428d4b1ba46064651824e31fa1d7c1bd121e336c024876d0ed61a9463f8c6103922f1c5a1404b809206f4487803d0ed60c843b38769064e012c64a8c7f19b2336c2f88291178a1cd400f84b92c4233442ec83af109645743288c6103923c7c5a184dd0dd919462f8876b0eda1a92025c8a70092194414885f10bfa01240de803d0ed61d9c35b8c8b18e62ee400f873509720ebc425915d0e8a3114b198be709ba012c1e647458bfa0f2401e83210ed20c9cb088c53079a073426e8b330ddb1d745bd82ce8d6f00f40ea81cb0d6e2bd459746b78be21db43b58adb16a61a9630e85cc8ca332240ea81cb169e2b6c6344049837a243c39b804919b233d435b8c69039a2f1c5a740498e6e06f4487803d0092336c64f85fd193a2fdc5a9838719f21a9431488b1219258bc90c8bd509724aac32846a58d9e5884673465197ee2d4c5fd812318410e1e37d8b3c84db1b043678b3d19f1012639b890f007a09b41c3865100922f12328cc950d6e3184026860b0a5a1da429d80d3097a313426d884b0d7645743528f1f0c2a137466a875d053e06bc3518afe870f1adc3608737007a17f464e838718aa01243288bb480931bec02446b78ed61da430e82bf0eb50e1e36086fb0e6e32742fe803d009207341c386b71c8258ba35bcbc7166d0e1e5e38b1e84db1cdc487803d0eda1dac29687690a762cf402484db070e17f413687590eb6137427c829f057e205c02686ed1e3e1adc42e82170e89205e62a8bb517c631340258e8884db00f44878b3d009214b429d873709b60e1c30e8615102e31545da8c6f18ce12f413648178c2a1cdc01e890f167a0124296853b09b60e1c64e85fd0ed21bb414f875d09ba216c78f46ed8e6e2cf440b86ec90b7215c42d90c9116a2b9240bcc9d0bfa00f440b86bb219222bc572cbdb0c521b3c3648cc68ddb013439b8c9d0bfa00f40d781cd15ca18a445890c90dda2b846268417166d1bb63b48b1f179a105c3764ae58d3a2f1c5a543878ed232545e28c4d097a212c35d915d0d4a17dc30e861518c233540268f1f09ba0e1c3ae46a58ed61da43ac875b09ba0afc78f8c608093243c01e876b0ed22fcc14492c70b9e17042f682f70eb20b0415f84dd178e012464a8b4319a2318400d8f1f10ae432410383ad086e2dca024c5fd0ed21dac3ac84dd079201241e6885b116a18a4a5a81cd18ca1b3c6374387853e06bc351869d15f50aeea2c80f2837b295c15d81bd0d82181c487803d0e6e105c57286a516862d3c2ea8629116222bc864915d2c5e0b5c58f8b2317e64aac25c83868d4b06f415d86a505124b1c12282fa8d4b06f415d8a5715ca1cdc24d8607121e00f4296853b09b61a9466c8bc5189a212c8ae93cd09ba142a352c7370c0e00f42ea86a5116222bc864915d05ae00f40e68bad189a2fe4634911b057a017430c96210b8206e46768b1919c92eb60e68bad176a446c15e805d0c3258842e081b9179a2f2458cd0f5045a11dc00b8b5a95cb00f439b890f192a327430386c10c5222bc8ae82d717d2105c59b93cd09ba126c296853b15ca136c2854ae597e6170488d871d839a3152352c6c1007a18a2328ce4118990e1e01e85c10bda446c1c38b19169d0e1e2ea87010c5222c486491852c560ea438e8651168d0aee0de82bb121e1bec3748cd5121e337c3c5890f19be31fc18c83210ed2304c1cf838685772b940de86c10c0e00f42ea82bb191a18a445888af2192457446082d717ce2dec599801b039a58843748b2918a6320c64384370d4a2d9c10b9430991b0c64190876903aa2fdc37d8b57073e2c9c1c3c38712fd0aee64681d517ee1bec37482bb16ad323637d8c8d0f161ba46434bf7807a2bd620b898295cb243c64a8c7303aa072c59b8c5515b7105c8f44a57807a260a38ac7670ed21f4a0decb3d037a243c38a8af519aa58846688c0d18c2295c20b8b4315b61dc466c8737039231fa56dc7671351295e668803d0ece2ad4573803d0a7e14b43b487ab0cb2195c52b8adb040e118a55ac03d0632) (ReplayFast.packedGroup 6 0x1bb462c8cb303920a2c63b41bd802e182464785e7033e11fc22d803d0eda1dac3b48b15114e23cc5b586eb195e10cc65b85cd0c1e18ac9e18cb4811b023400b860916764b040f48c8f0bce067c23f845b007a1db43b4874521ea32ac5b585d90862194442788bb037a1b0436385ba837b1db43b591cd0d6e32ba046c017011a2cec6538027037a2dac03680170e9232ac0299609033e005c647803d0d210ea62388b94811b067c23f845b075212f43a28b468093023402441bd833e11fc22d81bc8e93067c23f88b48e83185c2e646a58e8a32622dec74519a10ea601e83a90812260a25ec4092abd0ea625e819f007a1db43b58b4316962cdc2e886d10c2e10c42e685f1169e1d0458b86a524fa22c445790c90f3631341d48b1f1d5e16f43a48b2f040e46fc14481cb16651d2630b90c700c20a7c1ef84dd09ea1d245a946a58d4a2d0a3a0c6d10ba246f486488b10c521a962ff8b2f0c07018446f44bd833e00f425e8b43166e17e43018b170d231a448de4603833e11fc22d962308e22c6a25ec4bd0c051a4686486908c07180c01381a5040e009c0d281e90ba2067c01e86a516d210d435fcb831166198a352c027034a07a42fc85d1033e00f4218866311721a46458927c8c07009c0cf86c70c7a00f464a85d9086212f40d290f503d22b5c5b944bd80aa170461e419f802e067c35284bd0c06329c2028b428c07179c3048b3b083229ec3488cae897b1a940cf8603002e00f43b6876b097a323c65385d90bce1afc94c8737177a32cc626884b0b9a1bb62fb860d0c1e32bc65a863d15b91afe00b8c770d7e184c0e48c588d7f179c53b44bd897a067a31dc7670ed21bec31d46a58d7e067c35280170dda2fdc59d46ed880a58e45a546a58d7e067c00b86ed195e07343528c588ddb1afc0cf8603007a1bb439b963919da1d0436086cf167a33ca3a0c5d10e8207346334741a18e0a7c15f8cef0bf61c0431488af0f3610043a484dd07b91bb635f819f2c72075464346bf833e12f435f85f90c061b0c2e88017007a323c59d86ed1c8200f43288b6b040e4a548df8cb3051231345de46ed83aa31da35fc017080a105c348c0270d2a00f4195832123d24fd462c8b95047a08744a44603802e12f4b108caa8b774f5465744bd807a10044c14405880a557a0cfc45b033e1d1465f419f897a324400b8ca30c1232ec2ea803d0dda067c63d8017194618243488cba833f005c6518609197616ec6628c91007a067c62e90c700c20afc664860311be330a301c5fb0e02175431e906b1705067e00b8ca30b76331425e8c910c06067c35f46ed99861bb45c146bf8c121afc65d46ed916243243288ad48d7f073459f805500d9180e3048cbb0bfe175401e876d0a7e1dac19685350a5a541c5f985cd19922f0430b8701189a41a466145bb802e328c3048cbb0be256ec35f44bd802e328c3048cbb08b600f425e8b6f0c0632fc2dd874119891a460ea81cb167e45ac62e46038eda1d9cac945bb99221d9c21b8af11922175432890c911622e0c66184370ee2333452d86590dce2bb225ec0171946182465d8c9108b600f458a802d237e32fc0d282670be233142dd8289178212f4626808d10a223442dc86570cb2296a2ddc0171946182465d845b15b102362ea8c4d0fc643242dd8ec4802f005c22d86ed0d22180c65d85d514ae33143a2808d14b22dbc01691bf034a2b641448bc12c5e432445885fd007a1da4b118b9908ee330c93390ac95b331ec0ea81bd167d296600b845b0dda1a443018cbb14ae1d140468cbf0baa17f401e876d0ed2194486488b114b24b1c1448c7b039631745c1890f198529662ea8651219222c421b8cc50a5a1d9c29d8bc109b612f452c8aeb0cb218a2046c1e90dda005c34886031976175401e8cbf011a330c31e86c3040e2dbc21b8ad7a18a1942046c691002e023456ac20716dd02363488017197e07a437686031976175401e876d0ed2007421b8651109e243c3f78c5d039a2cfc40b808d1731295e2ea803d0eda1da42f8874521ea32fc5b784370ca2213c45d874103d2198c661890f0d7f31740e681cb0d7d1d062f881a518b6009c63d81d5167d1afe59f912f18f5180e00b845b0e8a179c34886ed002e116c01e876d0ed632fc35f8cc30c0618f42e6860f0c26332462e874122f22dba3a0c5d90ed210dc328884b22ba1f7c78f874115e51afe372876d0c1a1da435a46918eda1da434886bf0c1a1b9435a48f38eda1d9c36d86888d7f1bb435f84310866005c22d874516ea588c2368ba08d7f1a4435f8a570ed223cc11a80ba94af1afc00b845b079200f456b8ad5083a009c44f86bf15ae1a443b490ad21ea11b452b8b5a95af1a4435f8c0d002e116c45387670ed21b4436a8c6519d6072c31d8c828d7f1afc348801708b61db43b4890f15ae11b456c962316c6073440b8b1695b30cac1908b8916b6072c1038b8d237e51440514ad796e600b4103919911e711b45ce46bf8d821a44376801708b60f2401e876d0ece1da423688f30dce243c52b8cd119be2e7463085d90ca208d4425915d1e3e137435f861519b60b5c5f78ad70e6e205c66c841d0ee22b6256bcc6106420c9c63f82d10392495c5a14a578dda00f452b490f845e186435f48f3802e22d622d87448d231bb400b845b007a1db43b3846b116a1b044798ce3162a)) (q (ReplayFast.packedGroup 6 0xb6c7b04af5986a2bbe26b936a95d73ce4ad48f5095d30cfc5864ae78cb632b2572c54d121d2b8eae29073276d2b8607f8ec095bf153419a95fa95bb52f47b94adb87da366a3fbd45b01b21fda56cc18b100e571256bc7bb232d2b5689d838c956b559c44c4a5989061682487c18f121d295e40390f2924b19ec99a490f8b3a23ce86184b4900f201c2ce48f185e20e7a46bd0f3084202ac24192f291a3121421092ce917b0d5433e878091770d5497c48b986be0e2245ad4dd261a1302459c1d9115f02ac9a448a7890a4cc243cc4a11ea1216e3e6867d26bd21463e688928fc70d5c0b24749868a1d223efc3e71aad1e6e80a84371bfd1d2612c82f1052d1d1619b94128e6f09641788371059d1c8e24188948e3b0db498746ed832644f235fcd61038a3c9a35bc6e901491a96a1b8f128d2319746564663831e0364afc4655a246166a328c375256d0086010915e8c1315dc1b395bc8bf70fcc6d345d391e231b22e8c37f02f516fe1a2825905e230022ded0130b6240822ddc4351e7916e61a187fd20ee505c5cd45b78c2a1b7c90b45a58832414a25ed1bd07de390222dc2b724c5102e2e085c70d190fe6029923286530d0432c854b0eed09b62ec8650837b189c5184073882647f2024c55f2bdd00f63678072802f005c9448319064e00f4024840d2b910126024826d037a3312136d3bf002d06f601e801725120c641938713052e13542dd403d8092005c2f9803d0eda1dac0de9171065209b466183f91706235a1fcc26d0092005c944828b198a0ca4b0581bd0c3a33242e9870104ce22c48c28723097216ea136c329002e582c0de876d0ed617cc8b89289051617dc1338035007a4f1c20683871f5212e41368ce319e633b42e887710d9e18a48c385b884db005c20690f9085200d49e383292c1606f430e85f7187e07a401e83f919ce09b42e88663116618a21fcc03d002e4a241458035278e10341c390f908520ca461f81e90ed219542de4329802e582c0de86130b4906f600b92890516102c1fc85a5097a10341c390f9085206f403a80172c1617dc61f81e9007a2d5c2df8b4f296a1dc42e88629116616da0dec01725120a2c22d83f90b4a12f41c3840d08160b6c024960b074206f431083c92c5207346328c6718de1b1419441bd802e0fe42d2840b037a005c944828b07f2169425e86e9070e103401e85fb0ece31bc63487710d9e2b8a2fdc3f9039a16921fcc017081e3c141fc45a5802e17cc5f9804919762f145fb89251685116e00b92890092582c61f860f0c2a4bc420585a51976334466a840d17ee0e1c87c8fa91686337c3628ab50932116a2d2c0170816582c30a84bd070e005c944828b0bf616946718cf30ee233b22d2c017081a43e4944828b187e07a401e87690bf6169457445fb802e103401e876715cd169621485a50b7b33dc67585d30d7d169636487ad15c2126456f44bd802e012462e83f90822073459f4049802e11fc024841107f1012625e804908fe005c1fc840b07f632aa25ec049002e102c5a38049002e102c23f83f92c16103c668846b19c618640de419f88da11ac5d24049809211fc00b960b07f2067c20986090c1a2cec2358b4a833f005c23f88bd25360fe4284801708fe22f40cf87670ed21f4c2de85a51611067e00b928925e211fc45e929b235e0fe40248c3f048a104428488cd164d012623f80172c161d9c3b48049081e067c30c84bd25e222f494d850909a61f4c2de85fb039a31bc0398c688bf716f43b38b7319b2337c21a877115dd16f636886d319bd12f600b804908fe12f428485bb917a4a6a25ec01708fe22f400b960b033e1864024840f187e4a2494d92f108b746bc12288cd180a0734609419f802e01241fd840f0c9a11fc61f87670ed222f494d850908b6067c42d86fc88b71b443638cd4833f1da43b387d3011a1d9c3b48b0f20b244c2046ccf308d632da024c47f07f2005e01e819f011a005c304804908b64a7430f90c700c256ec14f85f111be08b41ef84dd09ea16f425e8c9b08e22e4225ecdeb109643243cd88b1097a33b42388ba6897b12f42388cef0bf647b225ecb831749116e02480170c1202340cf847f08b600f425e8c9518c2006c2ec8431075a212c0e48c7f0e6e33643488cd50b7a18142dd46918eda1dac3b387690c2e173485686e713221dc466f45bd973a11c466a45bb992a17642dd8cd50c7a1f7c380962d19b516ee11a960e897b023438e819f0092005c046803d1bd6432445881cd24fa17ecb168c6a8093005c304808d0e92334402481bd839a3192024c749002e01243018ce280931d2464c819f002e182466886cb097a3194add85f119ca0184863861f253a06f42198b75005a00f410381a107be099c27b84f525260a2402444bd8e92005c3048cd1039a02320dec19f08fe116c35280170c12067c23f845b0b7a023400d819f22a6432445885d5002e02340cf847f08b600f40e6874518ca58b403088df19ce338c2fd86cb0c51005e0cf847f08b6005c0de8745195506f600b8c8f037a329c0cf808d007a1db43b48deb219207344588c59121e2e0c65741bd811a005c647801b033e00f42f381bd1956176421883ad109e22ec25e81e90b7621e465745bb8d8e473225ec017191e067c0de8cab0862023400d803d0bb20eb442585e70eda1dac96185cd0c26) (q (ReplayFast.packedGroup 6 0x2caa620c0171881313e00b8c4e86531edc1944269867209a2848c02328c11876a26909083570c140d542ff8c3a52ca150c2ff054141361a5904ca2bb48aca115149aac656d28a0c34f2b2d44ee1049598a273062caa1513183164e12897c18d2575058e1c18162a24b005c93d5123ac164a2a88dc017254543162c7956e9ed7005c7b550ab86aa4c42853c58b223e079465a509b8b1632d43d150958b1641be1a5837705231f0c65f8b9481370d5c7b7868701364d441488e8aa0d71efca02487386be144c28b847d105621cc180912495ab2b542cf4c998f823262834c76729f1413e1c0832ea08f0d84a7d90d8a043426c79250138ae644fa7d7c57527193e4e1b187b52b653e262c387a49ee713148b74f7186f20b6236cc699090a1b627a9cd79038e36a206ec4a701b93c5634e882a9e27161c9b84b2f838e2cba452c8a5060a42c256bc54b15ad3c4619a909528b93b162b495e68f2715d43c94e898f8230d2738c4f90a1d1f8e2b687e29bff152c3d695d2830b0614a6e4deb898a115268ec4972409207e0958d1c83ef23ac477881f0fda07dc183838a9bcb0c640b04d4d9e22353479181c51e31369e3a18cf8914b315c4528bcc84a70cec0c682529b371f648654d9986220b3a67cc25529dd33de3348cf70f4a149c29990cb062a192a67bc311063a432c295864a99eb45b488c4cf38ea2328a677c2dd2a2133b624292fc8d5f1abc3d34ceba74649da672c48709162602671d601126e24ec32b893e99b7336c69e8ed7025a39c266dccdb1a4e049c7494cdb8242047c6c54cd98906248a66ac48312cd267e241899e813f0034003809e99a30dd42c4944d28aa310c0a08767069630ec3e7839f24062dea667c7630aa220b2664c37f212507960f295e0998f03fc0fc4cc586fe3282661d07321e532fe62e87a299770d242b08d3519660582604d079289a302265bc57118a532d63a8874d0b9932cea2a8c89188532be3da8bcc916b1ed445a4caba48a1302654c5870f920ddc3d148498b122122651c58b0f3d32862c4909320f605ea64fd48902dd32763e08c9b86a21e0a64cc5870abe1e8c62e87a49923577487948b586c62eaa06ec55301ba22d2647c0ff28c532362c380ba991708341a58250991301e4015907a990f41e4188918c98ff30fcab8845e98e7157c2c4835702c234d49d0909302f601e483d4c5d8c2a44e48654c5980b60f623a0c63f0e8131561b787ab2611314e2a3859e95c7061c5714c47876e025c22e44e3894e15c42714c318aee3ebc2ce4c2d8c3208bc22d81ba96bb1d7c07d8758915300bc91a83c70bde1e1a3f2c64122fd1db61ed85c7084d0a763779238829b0534454829d16b9189626a9140870f152c2ba87e4853b260c14e876d029a22a48718c2d070e1892616c321064e014c89582d2853b1db445490e30c460cac29f83270a7608b41c38c3100a653049198983010630b414e4c318c4a260a616d25d00523c52474c55111d10b4e7c982d3037130a64718c0da0da32025aec017181a2d746164c0d802e07440e58c2896bb07440e38c529153321c4544b4b87d6260a59fc2e522911a2e2f086eb0d1522a600b8c41029a31fc03a81cf168518ee0198c728753113c8cc414d8eda18ec0a6419f802e07340e98c28829b260c643814d002e067c6208c6100ea07145a1419f829a321c3b6839d0752317462c83f507de58b45978c551152067a1d4c0170752071c00c43a9990e0ea4b16807519150ea61f783f5002e0ea445481c7186122a63b587670bde58721d4c76d190e05341ce83a9033f0c84193819f05f2322414e43a9802e071c595419f802e0c641938055246645d20a6c76d029a1b9c606414d990e438c0a68cbb19aa11ac653414da1c6005c0a680191946330c0e98b3f11522d720a6d0e3033e053400b846b188e074c5a5414d802e14fc29a852d0a762cec0e9814c833f22a40cf83a9195d22a60298f8911510a76b09829c9917189465d8b4307d6329a62ccc6118b20fa462e4c89a4ba0b62643d14f0ed9320e3b587690c1e1d6263dc3ed130531de3b583210ed20c9c16882cf0c1e5892639c4d501e531be01291588edb005c627876d0ed601d45ab81d3038a337c63786130b9a17948298ca1199a31ae1f8898298d30c440b04ae385d62b8a0a9c0d902a5319e1bb94a28f3b1e743ac4c6586460c541494c4d8ece1da43ea4c45832a07d261ecc3d1d66353c08f8e78987b39b4690811d1a6d30666c48d8d07d2362a602c00b23912fe657987b515750986383826097ef0d840fc4be3990241bc8794b6b9ea62dac7a14bdba4fe22625e6c33105d60e325e4c6a3261d2f1619b88ac9783161c3cf4bbd9126142a5dcc52d0a6a16ca5dac6f70fa92eb61be87a4974f163c5ca4ba586de4e2c5db4b998f622e625c6c37117192e861789108973b15d46544b9986da333a5cac7c321dd2e4619f945a971b0bc47b04b8986de2eda5c1d415038a074c7e346bf8d7e3c725bdcc71065d2de60ea81d11ae92dce1bb90b696df4bdc1944b6b88ee38925b4c18f28b51f963f287768d932da436a86c9208d2da681f86cd209d2d9e1f483f51b312d8e2388f4896bb11dc5cc4b5b8aa2129c06d88e88857129c06c842b10712cf63da959e966706b47584b1fa506571258dd0ab26b52c6621984311bc92c5e1b0948a961b) (ReplayFast.packedGroup 6 0x1ed41c652838706163c9f295fea4ff47bc462936b191249da93ec1d9105549ee2d3856124b23b2c09f8769226e4734234526783022eda931c7cf1725494624c85b2a49f108c2e650c5a4ee48dc86252458e623dba91cc02f0d7948ce1eb83d90b82001c1e1521d8f8a0f5c976921ca45b0d4c401808f02c20254662521d8d562f02744c561027e1f142c28e89266a17a43348cb517821aac9cb93950e121f9421394ff0fc547a63c4829f23d148663ae8034a40b0efcab185ef0efd47f61c08c98a3f7063478851ed8ac20d4c4018c8902c147a63ae87430069446e2c485610b65442e2838cd0a14b0d5c64c47958b061e5282bc337276d411e32b8b6ca0430df464c4fc7868a45da585cb0b1f8e0ac63dd82b09f8f2c2c7bbcf7715a108061008f6a9f434e8c0bf4f97a35e03a41a7947f04020a4a7c4d4c30e624c927bbc7ad15a5399e12c8e6705353da67fb8dc503923f1a7b2c7b922093d7633e87bf26693d5e33785cc91d3315c47488ed0a3a223462942e185c20b9454a4f4b80b6442a2fcc55f0f0d16ee2dd85f89e7f1624085817a9e671134ab14f2586660e2a78dc35f227d302e1ab8c0a9d7f0ccc7c9429186ee0d2c2b482908107078c04140ed802603b4079808f2a513a161a9918c9c830c6c8524e3f9c9a11b47f44e3384de4f9a320c5e90c821732716c1892be11df63be87829bcf1a8c4594de18ad2521a6afc4690a19342e2ad850c99871bdca6f4c2d9f4230b47e081c51b7930b60e981c71afd308637b86ef2669307e1a8873a970706b49b34b7f99864412463c659118d21ce245869d015621cc89c4b19a28e41cc82b48c78916152c46348bf830e451a458cf811b2207147d9462983b251ba2ffc331208d0c7e18f85370f4917e658c8de08b772bac58c85ba8aa722fc7db8f85038a365a25ecf5f038e3c9a22dcd0b03de372a202cb83282a3ddc0e68fa685af0d3407d42c98b123c4c94242c3a2de150a15bc3811f110ac63da89ac84db4c54925879e8337066c9ac424985920b0c197417588660f8c62f91e505ad01660608043000900d601a8f3f02ea3d7402c83e107ca0fbc1f98f4b1eae357c87184052041016602c8ce704da09246af426d85623c940ba8f5d183e30840ea81d31e662dfc78d424980b2339c124826d23d90ac60ba82b11eb909b60ba8f5d04da3c94158c1cd038e357c5a28f1a84db05d47ae8c1f18420ac45bf916b1e36074c6af4059849205d47ae80591e4a07340e38d5f1e36009c2048417113e17fc7a54059849200d479f81751eba175402c85531e36074c6af805322d6228420b8f651bce3d5c36184bc80b3092415880351e7e05d47ae85d5183e016446f8f650bf21b0c88d802d1bce390413642b182ea3d7479991fb23f901660ba8f5d183e3084006800700b2014c0308e2d1abe3d2c0ea8f3325420ac40fd8c2c85634a840d081a504ee17042e1822b0376079c22d4249806a3cfc0ba8f5d0baa307c61080751abe006c0ea81cd03a63ccc7928f1b0aa62dfc67382490c5222c48648b2904da10a46f3802d040e531c88d42499842307c0ba8f5d03aa3ccc0e68f2503a63c6c5bf8ce70d9e1b0c7b48f6511be08bc98a800704920ac415b92a11f2d2dfe2f6820911ca068c0048007050609dc924822b0b8e079c22d81b88aa705d42a98f5c94f7097c9b2417582ea471c6af43f9841e092a0bac3f91e4a48142f3929f1e96179c78292191ead02ce02b817501650fe67828f5707f238cc94e8a7b1c590fe61fc8f57045e11c47b245ff9d0a38b21fcc8cf1c5900d61fc8f5d006a357c2ff8f4b1c7e01cc75f8e2c87f30fe401a84111abd17fe01a8d5f16fe0ffc1fc8f5c861f07641874035806a17fc41b8f5c8bff073479285ff1e9648747ab846d1c5a01648f4521d881a0fe290dc84701dd48160e28f1aa3d347a446f8f64a3d317fc7a583f9081a47a22ffc3fb07f300d49028f33099e3c6c0e981c71abe0fe479244cf8be62fca01ac4cf1eba00d479985ff240b07540e58d5f24a23c922ffc0351e66133c7ae841123f9154e2fe85ff1e9500d660f8c21240a3c9490d8f1b006a17cc9508553223606947a5805903f638b4616cc2d1d7d486e9028f252436357c26781d31eb9486e0148411249d48162678f5d039a357c301c41100e917fe2ff85f91e4a180c7b24175816e05d4ace4747a54e3162267c4cf0e8e3d5c71686ff14f711b47a54747881e38b437c85e514f61d1c7b284771e953afe23b8f649d0b11b47ab44cf9d0a133c02b804f1d7e047c6af44cfa40a3c6c01a840f1f5243e426788e522f24a3c31b86f904824fb405b5205a40a233c792521988d637547b24e3f809e38fa902d205038a357a902c04f0822486a901c4d502c147f60ea8d5ea3f745ac8f6cf650812105c7a591e988d63d5a292c555084214928e6c07d0886449a8e4c3572b49112e225843f098a150a8cbc4d52469464e00580070231461e1a087b92a921dda8c2c4b52186236289ec3352279087e1b2821e9a3b158c68e48d9831e2362623c56b188d2b8e1988ae28aa7005c9d941538aa6054a8bfc141283917ee1f785faa2eb0b848c94b9d8f622e7267bc7bf19ed45c6012925e8d5f0e043575167831a51725d0c3711741457e3d994d08bbf15a4aef41998bbe06623f2c4490fc9454633991509893005c6244b2b802e)))) (q (q (ReplayFast.packedGroup 6 0x182630491ef274d1e9eb08918e8c134e9c2c5869301ee1e9c7ae961d20c6182433386e71f151826acb860917ee24a2b0ec4f92be11e9e07b93a70b161da409f86932c3a418cac6961f0ada231427c84f31ffa1e9c1ad81f91251587eac685930fb624a47c581f906c21822b0ed3a70b2613e45cf927f0fb5586ea7e87db2bf158661a98160a25344a4959815cac2f473c91b821aac270b8417a8f28ac2319c4b07d2ad2391582e9b58769027e0e04842828128bd57ee3228081084d57e67c595fb05c357e4170560986a6162c1c18c0885c30b84552560797e21e92afcc2e12bf158060888109002557ee7c582f51e6957e61758a8eabe32e7c37391ceabdf0b94558466d870619b433c8cb521361b748e755e7996a1a9c32555df8fb6489aaeec501273614e49be53a7935625ec8318693274e57362a4898ea74f0d8c98793a70d46254c12089a2ab932f8c4a955bd8d46254aaddd4d912c91826490897312ca120c30455b589062622ad9c5930a2156a6241898eab4b26ac2ba859f11461fb44bd89a90e8a25b262bd0771352257c62b8996ab3f265c4d4871b12bd56761f18982ab33096416c46738d0a19cc2e65567aace004aacbc54b0a8e2662806c363195d36166c28f68a007103c20a845e8d134fdc344427d802e09f256dd00d0bf62b6c8014fa186fe3e82548c2e505d62a42474c0db11d155be9d49150aacf46040a7518f802212cc8c755638482026aa59c08f296555262a48af2aa8b2f34550554386a614a42598e8502c20254079406f80aa01baa96c2eb15a954a618e944d23014c562c6837f20f205ec08393a2854f06b41534c67a62a492c633551193521edc4d154fb94661edc51854f993561eb44d453eb946a1eb451953018312249a349c6932597062449452bd831224724cfc48f133d1a4e0a0858d272653bc1a990630d260dfc0ee907902f602bc9f5939f012a512c0ae8e85006214b410a832f04824b2c95e4693a9de1a4ca7a496792ce26b43db89a692cf1eb43d889a48d274aac2c6928d06ea05ec08390630ca24e4c2c994fb29f24b9498087c721ca1a4ca888967131a252c245941caa23268c247896d283a254aa7dc375289a0d4c05b93e5001203b4aff54f98b1a0dd40bd8107289a0504a25918127ca42fcaff852d23e14c0698092e4a9eb064c4bd4f7785623dda973c7e50d064b9aa77c18f1225537e8b68b8aa9a3003c00380f2a99f047c74d53778882128215dc025057533a600880c919d1084e9bb8213239121c634c8870a98309647b8c1b31ee1088e1bf8c7282d70d7c07e82a102d62034838873f104e20fc111879ea96b097c8f354b3812a004a91fc7bd16051c36386923ea9631a0c33885cca94b0b2c38794a4a94f0cec0ab51458b8a4512a51c499263922ae8da88aaa9131f1c9b748858a96168444293329b0b07546c254458d4a5114a1a548783f6081419754458bce5112a37c40f0df9088e34a822285430d8417280fd02d620344059071104e20d441f82a0a8d301d46b154618aa25432916c11922ba031c7c8510f8ed6443a556caad01fa28ba575c5612459215642a81148b7716ec575545d86ce03f406c95eaa8a34acc8948f90a87f16c47a05437869e504aa18c55918e933e607b836519f15036350878d0c0e11e2111d40d0445509e9f790870231231e1a088c6a847430444791910122042c1554693a50a1a4c2504b5da56a2d72a0ec2e72a89506e19e8b2096b30b945ac5417a0da1e4439f9071298a03dc16a81b1258a097c970534fa95e004a93dd2d91d96158409f87690b0e44dc65491e3239a49ec9a78542a82b2e34ae18ba0a827158469a816100564fb61bd8f3f00f2424a9f5d36b19122312975c6a309064baa42dc56d10b543a62c0869d015643cc8748ceca7cf15d424193d5884243cc05586a325e512dea0d91468017002c25b40fb868e03ec178916d033a4e925d8c55d09322ec29dcc0cd27714f0e3e19492a77f0bec16a506586c60ccc8328c80a50749dc2c783830ed205043e3824517ba4b94a9194bd047247c4941538b8a964e2a9dcc05d02314c9e30a876717e24c9c12c94a6a767120c3518b3ca74f122c34c8b3ca71b122caa5538ba666221452c53858f9e1c9255acab5182d4dc62c58311062e1e949d4909aa6cf162c25585650ece1dfc865872d06220c5c84d93a70f494d961be9468a69317bc1df533b8cea57d299cc56522861dfa256c5650f061dfc18986810cde45b467a84ad23494cc61a587c30f054ca60c183612b994c96258825ca623060c879530d9bda4ce267bc6a719ed4be63aa86aea5470dd42c692a30ca105fe2c6939f02fd4aee3079235a59e18c25f0c35725762f8491a87e2a5c3024404b801298bb1e5c62e52cf8bc617848e451878cb2461a961c07d273d3e562c684ab0ace04fc0bc9079190e4e7c1908f94a58343046449258a57700cc448931b239105f625585670a0a1cc4a6180e9235e05f426d5235a46a472258cc57716314ade3df9335186a19a48a18cf38d5633ca955c58d0ca20dd4462936b254732240bd47238ae61c8a950d3e52181488e259810701be488a94fc4f109ee05ea155c37f274605da150c2a105554a662a587bb0b3d4a562b2906ea523163c14850dfa1be44d2946c34906ea3022454c3570ada22a43f1803309b20f1c2f591c8a517) (ReplayFast.packedGroup 6 0x17c62f885108e17164c3e980730d26233c8ff86510bc64b3c7b795e9131917c61ce91c1287a19b49298f6f0be21c2ca175253894256825fbd29d0f5201cc34985930b161f0c63386670eaa18649ef939b171a14145fb41c18d2601cc2c9839d24a60704a00d4350d4a082410391df081e5004a3541c1a4020704208841b1e32540410482072803117c82c52538c6e01d4a1a516b92a243cc49347618ec2494a4c6d05928024bf48b58b9927ce2632a00c92712362e6449653758916268a97ec9511236483e6138956a2d7269c49690e9132518be967862e8efb1d9c99a856d0ef90ebe35383aea177533c7704cef81fa2aba543c3b70839237e54386a31621205e5bc8dc48efb1df4a5844198ae64bf21d7c37721350e5e1b8910e84ff02ec5f89374838312841d78397073a0d1c13f84190fa6477c94e81c1082e15a43438415081a47040fd8207217614cc2a082cb2bb90706343805d102e070488a8099076e500485d853319dd10662c587550cce106446f916b0c32001c08886b91ec2170c20a954288331d542c5944505aa044420c427f89420e74ad287d30d0e3dbc2b491df0376483c28284152722470413f82070cda15049be55a5873a319c8ef556f8eaa2e82aa1c1a7238150be13f873a88331064a8e8f1899df150420b8ceea3bf105c20a94349f6f4e443184f7f8a4e477a790c58b0ccd392e7908e4b1e5118e62e28638912346cc44887869e57152c2a689ea94f7042453d4f2380323c8c6c581c51f593c8e0e78f7e9e333cac78c81cb285d3c6678c81c31e453da601495ca9b0b3da46c28d97039a3eda7ddc0192a8607440e18fbaaa873f940e38fac9c673ce473e80191c663d5268fc1271a3d4ebea4b83750b1a05040bd93af010213caa80cf4f1e52072c790546b9e5235540e48f20a1db050c8765457a8ae057288fc0512891372625595429507152c2a48a8299df50d48e0929d002e07ec12485008cdb005c1a381fb1b9101ce349859300e61ea488f8b971f164e9c33e88bd1eba4d9c389866d12f6265c4b6891319de257a9d3c97b26a71eec4d4526199ee32d42e686ab1945462e3749612a293095406b9500a23f01cc859c97b19ab1ef44d14453884202ac2294adf95be1ef43dd8b0e95bf2b3c3db8ad0893b2b4c3d88ace80e701cc4bd439389f208d488f410d98a6430c5fa4073821a090456f810d0d2601cc7b3936d23a901ce349810d15be0e4c6118cd529da01cc9a98adf19aa2e4c1c9810d0d2630946119087093a57a4ad24073885207741a6819d0d0a3c4410a809300e53356086824119a942362c5936e80e73c741f08c2518461374119822f2a9a3c9c1e88f4d1e3e215c8648c5f1e8212f403986be9e230d348464cd5abce2b7e086824115be164c3ec4adf821a0e4c2c982410fb64e9c66a849d0d2604341208ade99ab04344c0d1ef24ee13e4a3547978a5242ca086c49d2c2e4e4c08686932bf119b645e8cf719e64e52086c66d0b261e5c3eb8393049e12740869616902f04440848b30821b164cacd85110cfe57a434993932c16452439f810d26ba26ac987869522a24be41e7862b0c4104369c9858d028215a433f817909ee043427786e70dee06e4ab786212af51e5e127866d093a57a41c987972bbd19b624e9617049e164c33687d70726566c24e834d0d2616349c9898129e6525c8c5952924c24d7417c86f7102e50d24c0d3932c16163424e869302f204340dc898105f211fc66a82ef1e22244a336c66d049d261e4c38b9ea9db164c67294ecac37195c4885617abd2577a8cac0bb23aa3d9a3cbc67f069a49dc8f78057232a06743cb95f0ac170d741af8944ac130b8c4b64adfa0b2244c56f8928abf30be41778f348cdb1274af483930cda577aaf3c69329cf164c9f1c4a120b23d628a4d5e9116a26aa4c0d5e913562604af494e68fbf0efc2f791488f2f1e5c3ef466d8b1a49dc1c1866d29e6525c8c5944d250a46049f180812bce57c2ab3c0211e394e9e7b7872f0e52523297cc5692af51f7e8a88cb487274be42828693093a257c48987df274e15ccaf48693072629644c78b93132e53743fd89a320da09043df8953190226aa3efc9130fbe265aa73c9032766242aa46d1a5214d4be697c848713054be64af8693093a4be448953a791321ff4a6e8996a5f357a42b988f30b4143de2c592f893bf151c4ef504f8a9615344e949cb8a9a151c4e546b78df61ada7fec57521ed3e4e27a96169d0b15342a489d6930f13e48f74981866a3e4a4a4c00312b63a1a3efd4e713510fce4a48987173226021f6c3ed07e60f943ef43f39e8a0fcc6a943ed9e6e3cec1f68d509c3f050ca464c578a9a0cd478d4b31aace024c009495b9662243406b895a933f43cc4a347a78ed20774827460998ae226224ed3a70b161da409f86930b26182425585670a86267c3d3824120c6436c74280b91ffa199c17082f51e5e387c2388f290a0a12724cfc593274e182409f87690b1612ac2b385430d26418c86d8e8509423ff433382e105ea263c4cf8f288f4f4e9cb048609a74e1e9c7ae95970c120904aefc97b1252254ca0ec0ab226133564c4894d12d2120ca0e4bf79352265c474895e8f4f4e9c34985930c12418c3d38bf72c16093a5fbc5930fb624a4b0f95df1f1603f466a47a7a0c6162c3b4813f2c3657e43ed856d0f4d)) (q (ReplayFast.packedGroup 6 0x2f6a086c18f02192246019889094f30db497548c786c64a2a439c18b10e51ede3db88c694df0d447c445258ec61492164c383059129662a48a58914b0bac45243a58f720e921d7c7c7075d10662418418947f13dc7c9428f8676452213ec28f04f9084e0168212947715cc9c64a3786463e5a509c3711f8d27fe1bd8f3e93f713748f447e186d21f824f7c19320191e7630a879c937b2b7c566493783822672487c7cd267522b602788a09117175c757421985ba08620fbc33303ed1f860808da68f5b062466343878f5a0e1a3a2c57d15b11c161ab952a8d3f04fc625466786be0d8c4ab45298a9614a212ec7bf19ee0972294c33715a909761a883c9272a14a43c08675272e32d412e4043931e120c02144c385ca506a21dc1890906284a1e4c351272a1e0a0b5c18f031205ac93f8a13091e28620b5c48b139d02a62418aba80e7122c2418ab88087010c05487b500e62a3402187a91f1602a4039874529ea27f45408a7906c2152407e8c30815329fc039c0430e8a53d403980a91eee02a43dd8a330f523e2c2c587bb156257bc055816a81531ef43da87a9015228d45fc8549079102a6054843b095615949b38893098633dc33a937124c21724a9744c38aee3e2c2c58aed155e2a7425b873f08a510ee054958d079315dc52b40a9946228842a485731f16282c172859d0152289c95b8893136a243c50240a986be226445187fd0fda459c4da8f5d17ca27e2039d4f5008601cc0548ad327ce2fe2054cabb008601cca7a87450a921ea47c5836b0aee30c42ce80fd112e41c449b40738e8a286a021d4f50792199c021874501522a042bb80731516221451d43a58cae5432054c9fb140227fc2ba888500e627ba021c667008615245404043946e28fc1b085770cce53d42d088a30fda2f3453a866715020e940be94f5147e28dc21d866706c215dc2d0889720e205bc07c91390086226443d88631ffa2cf43008765027a1084416870501522a1221dc66707922a321d2c667074a15342a489bc874b53d43338a37147e0d842bb85a1112e226445190710ffa1fb40b787e1138102a62a480a90d3e0e9421c843b0c9a02148e487e30e26034c26147e1866a417c09093b68ccf0f243a294f50cce55245f1854914410e9e0e0888a874b0e9c1d287e0879353d451b8a3f0aee0d841e488ad1506168444b88a320e21fb40b780f7177e0d845e68a8b20ae0b6c53c936514e922b61e495510ccf28dc51f80ab22710f261e48a81079228fc51b94f50cce1efc7c58b191551199ea7a8a37147e0f244398aec879329bca7a8a37147e15dc2a485a1112e41c45df858b14f2199c3aa869506c215dc2a485a1112e41c40b780f710d604f42108479079214042528839060622b2537d4f5146e28fc2bb85490b42228c3f689d706c22f3444b9071177e05bc07b807314921d541be8391161a290a51fc74514421d144fe8549146e1d14a7a81c106be27e419990129473077c0f084269117222c4b94a3794fe2aeca7a87450a9215cc2d0889720e243cc50d4937a1e6281a331c5490cc51d366368c75147d1d164bd874d0e8a1eec54587450e9a164c585897b06be1d143dd87a90e9a029457886950ae610840398a6d03b249d441547458e8a2a043a2874d12f653d42b98af10a960cdc78d47458e9a25eca7a807323be29bc2a4857314b2228c3f68a8b066e22143a28a3d14720d8c7fe8caf25160dec087873f161a28da3a6c97b126e1ed43a689aa926f1d344bd807315362a04a7a8af320ca24da54dd4f512f61d3454d8a8d0a923afc0398a3a953701cc3a6897b29ea29be2a485732766296445187ed14de275e1af948a8e9b49fc4bd85732316315c3d487bd173e275c57687510e9a153493093972736243c54d4c57a31615cc93f897b29ea2a0462b89d6a31753d48ef87a91f162e7c05287510e9a07041269261272e4e6c8c551df8a9215cca7a8a59112e21ac929927723be029c05286950831506e19a94da911725f44428934895312a4445540191321ff4ab552538b1a199c60a869524a5198e0448662a7370d443978780a5fb0764a3d52cf8caa3202929c0a7083147fe0c48a1aa3bf0704a7a95a912f61ea4b0585732b9a44fe89f833312794656636892ea24b15cc4424c0f838209325fbd3c90fc506a60d48031005a1f8a4c6c73109b50706039823f00e609140e0494992ae02ac496470b92521a4e05589528b6f43cc4a94395873a5402136c9a31352506c4af41c183821a4c13683f3232909b613681c100e61a4c3b4858b06ee1e9494a827f2a22191461190fb29cd09b60e080730d2616dca88839504da46522f8c37111e109b62c58f8b04d916de0e08073068e1a4c2c98b9329ce128482c83f3181e162c1bb8f8b0f461e94628827f0b6e0bdc9fb827b0f010e56ad995111846539c83189490e16263405d8f67072a50048ef8209040e104422f43958e160e544d18f590d8e17c24c6c34706ee44941cf470b9e3a1afc20d84bc8be308247b143959846105c1ca91250d7d0fce4d587b113450fb64b58e2d124d07060e08bf70be20fb4282807487db164c3e98073073a4a74349870b2382082410394c3118a4a24af483ed0a0a33941f945f18d261ea40e08bf70b261f4c94e80730e1617c49008f990ca24e84ae395e90b3e4bf444b907120da45ac5ce90f31259) (q (ReplayFast.packedGroup 6 0x8de442886704fe152402182370a9226ac2ba85a111321ff46368912846f1d9c0e0893b126a25042ba85a1112e226483687fd14e608dca6c8932846f050460a810f142608dc39b48798d1e164c6718878910b219c2c987d3244d219ead4886704fe010c44292ab12f522160e08a79110a090c4bf48858aea22141218ad094f3090c52848678382010c2a4824310cd29ce4808c751261235e9c9827e8f3722643cd486795a63ebcab5427fa59609fa32ac655146909fe13f87a90382010c2c988670b160e04846936d0f461ac43598a73137a1c1446b4a7384fe1ea40218867211a164c250905903822ae4a888b0d0146378c044891290cf09fc5c78b8307e609fe965827e874f22644318c8484ff24a413f8043074e41642a490f71c5a25b21d3c5770a92168445187ed04fe07041d38867162e25ea433d03712690e9e2bb85490b42225c83891470b1607040219489074e2ae455a888513522c34aed8906874f226483b89d92bb62aa213fd2cb074e09fc4338a7893b71a644ed427f92520e9c2c9827f0fb2539a13fc3a720b209fc5398897135641c42bb914720da010c2c98af1264625aa578d06d0f221cfc9ad869520e233c405394c501ee0d2406181b3036204fc3b394492492128479481271aa929ce44c9077112e41b40e08a7326462aa213fc8990ffa225c83683a7038209fc99189aa956757044be43a7a5962f9449484830b262e0c332889720e215dc8a38b95027e07042a48043074e15b41ab88c525ae01ec5fc8af1156630361bc917695e3228c3f68af115a52fe60e0836f0aee44fc4bd43a7913241dc0e08a73170615dc45187ed03820e9ca9c82ef118d2fde47f808912312e562c98977172a2f96ae38a58972b164c4bb8b95179b228c5dfc7ed206d2e562c98977170622643fe81c12ad52e0e1218042967b50643f14af38ece04fc1ab837904b20cbc0f192070ada06cc0d8957b272a2fdc9e486751ccd2bc60c483612a89235e57888d714612bc63de8a5115ce274246bc5770f5212747c5956515e2235c3fd4af1aaca09fa24ec593093a503c3de8b1095d30be4aa08f3494f315cc60b8a3094ab1efc8464a45896a27424f8ca1d112a27ca28ec7a90a92147444989f113da296c6368a5522ce298a4f8c7b514a227444f88ac08a3b152452289ed0a3a296e3fe8899163129163da89d1179a2a52521c2fb1e6a1cf6176873c944706544fc49f18906198a4edc0a70831276644b88d7a0e2451c5574867831215dc52c47b198ea31b44f8451f98ea31b4521451d98ea31b452240438086263a13dc69d0f6d010e4a980430a3a09eca778b0d0382147c9418651014e4e4c49e81d90f6226944b78365091e15cc2108f148f6309ec021851d038253bc586851f250624f4a8887228ea30ddc2c5817b0ca205043b4834b0f862e543d182390ea20cbca8c825d0495147628e898e8f1b15244468867267d19563d88a308b2f4dac3b38349027e0dc450990ed29f9147628e89528a8b063c481451d84f6010c28e851f255653ba28fd2cb04f51476021851d0ca2029c9c981c129f2147c4b8894114e60d940ec8b8311c5147613d8189146a09ec0c493eb0382147228fc0a714f11476519818913f230a499945139256246466c8894898315d432a878c84f7254c13d87a90086130428b85450a2615242a585970a3a1e242c590ef212a276434a89db1922288a28ec4c10a92070452d80431d0a276c2a48bbf15e513064c78043167a09ec2c587a921de1a541bb87a30ea21cfc7c581c10d22425494a856d1572235c489905901122ba4636899510021ffc33180d910ca21f428f851d087a2bc426048d7a12a15b40e0825d0ae6120c46b859d112e226443588330ffa1064ab98c6d014e241c4828cf904351a46a88893d11ae24a494189130d2226a259ecb3d13552bc63268af097b731b40449472979b120c57248d78aee235a59ecb3d131d2efe6f38a20967b09ec3c48043167a2efc95594f8977f4f9c4944b3d838224f44898c6d0ffa22642ba8b1989061672586c56d2129276e2c68b0c93b315342a289d9212a276a586d2ab251a54f2578c7132be92b7e62990c3172109ee13d898e95b34a344cb427bab5209ea566c7c71f152aee2b9859e84f709ec55c912513512ae60e0893c95532694999893a95372554892892e9513168c44c87fd15112a2e499889512dd2a266368895122929ce4d69333128128f649e89a90ba6244a500c70b1c5d26fe53984b5137d038e07180eb002509fe4888c6d127509ee241827b008609fc51e933525562a245008952951302e42c9894921fa397a51ec27f038209ec2a480a3147a15d42d088990ffa28048ca8902940315242ba8a010b4128f651e8de8950b4f4c4814a3d922e02244a049c38d32254213fc27b00861f3413f80430f9a09ec0e085492556270c2ba85a112a628066068896938728044e18a889403245c4a08ae9134d270e4e18ae7147909fe2a485730b42225c838906d22d609fc50089fd26b62a32500c549173243a451a427f8d3a483c13f479b8ae6296213fc699140109ee2418043212a15b42c587c321de164c0e080a304f61ba47ac427ba12a14bc2c587c306ee1e8c8778615252a576c1a5876704fe128490b86472bea411419784f9255a09ec5c3879b1ed2336a541c89710d649d420c4a818242) (ReplayFast.packedGroup 6 0x47bca26922b27924d648f395fe819b09141a3837703121da4136813f260a26742b882a70b1e49dc8f7944d023203343d380b284db09141a383770312063c2a4899d120a241c48888ff0ae2040412a848f0282163c8f7944d0b36046444b80cd10661e9c1368544855b084c0c482ad29de04fca2582d71252077c52c42ad842609141a383770312152402194ef260a26742b882a70b1e302443b86090b350a9e2a49301257a24ac24792f729d109b61b282a681f703ec13682ad04261da42a4804312ca38b449081410706163c8f7944d2456509c94247a183f631923b9cfad039a3f921f6c7bf117a33dc5cf80a50c2a4e52156c34d04261da40218377055a04fc1f6858f24ee512c8f7944d245641ec9ac952487db15244ce85710b3e225c83883ed047e253a1f6c8d712510ab611f8043042609141f6814106ee0ab43e18ba7264e2e7a156c043042609141f68549133a15c42cf889920ee225c41987730202247c5cf873f05ce1e84156491fa1ca163c1bb839d23de495ca224773920e25bc823896a87db15244ce85710b3e226483b8117048a0fb448f80ff12a21dca48fc8ff123e411c080892b12a31f0c76048d9933a24248c289588ee715c42a487ad1c5a0bf4590896e86fb0c0c4af40fb84261da42a4804304da096407d823f210e45fc09f899d1212248446c82410f5a22644bc82fd017a1ff483b904728b625f4a61897481f725ec1368259069a084c1be876905e22ae41228773027e50b419781df01f61c4c52c8a230a9215c42cf889920ee254449392fb125503ee1be8769069a096409f832f03be4fdc178942d01f655dc5c6805d22111dce109826d05e22ae46288213069a0bc412285490ae2167c44c907704b21da44a8896121fe07ec14a871313523004b0d877292c355f447f49518ae215243d688d705fa2554590895084db09b411f897a8f371ff43cd426d808625844ce897b04da084a511c0430b2615b43e19331266a083c88b87e292c32ae44b08a2294b3042c8f749618426010c4b0854914b109b62a4857115124a0c9e1826c9513010c4ce8a599252291646b895292c3163c2c98961252a142a4b0c5490ae2167c44c90770ffa0c0c4828961208e09144ae4303896a244a0a9c13b094e516c0a980d90605288e2a485710b3e22643fe8a4515290e4644c87fd136a31d450242ff95220e420f1c1e305fe2d724a1c61516b9084e10989aa91130c8c18a829684af095c44448958e8625b2109c213032615245e68bde90b7459c4894821913229623e6ca51112a2b423c6d4010b3d16e68ce94e501e510be87680f28427084c4bd430982f60dec4b24213842626aa153c2e7054d0c0e25f830327b9084e21785b90ada1d9c0218349027e164c42d8309118a302c96b94c700f61f343c6837524760cbc82c84a12456092412c82b304262284791478d8a92010c4ce89350f9a23142b6834925ae01ec0428767027e249c48c848f0cb61e3447d882117da247c5098a2325791f369b580430b261f3488b8c348613010c4ce85b910b615b43b38349027e164c544830906ea49644628c0b25ae4164a6395ab247601ec4a19117023209248e4823d0816439a184c593008615244ce89350b7215d42cf8a89112e41b44358899124e123c1844a898f9a29e661a911726d5216e021899d10b6416411f89438aea15242cd889710d641b444c8a79061225422dcc943090615d42a485b90b35250e021899d151215d42a48245128621dc2cd823f1515220e3a188829517436c1a4813f112e2264836887b17da2a2c178825925ca515c33680d3052a1c4c9bc894d173a26524a1c2450aea152443b859b047e225c836894312aa2e744d24943913241dc44b906d19022544a74894295172abc5ce89449513152449a89288b73226483b89a9266624f2217c5b929de120c55c8af1156a15242ba859f112e41b45f6889912261ff41a587670aea2b94636893112660bc412c90ff085e24e4428873129860a543219080885f21ec3fe8549094e03640a9939d085e12fa2dccaf10b721c8e0c787228b732bc42ba85490b3e226483b8a890b72240499989148b731ff42dc8c6d127d2a2655c85490aea167c44b906d17da2bc42dfc5490b3e22643fe8a8b151229cc48085bf127d2bc624182450aea15242cd889720da2bc40c78911173a08fc2a24af1848a152411f89a31732254a55cc04313392ad62ba854900862ce44ce89350b3e22643fe957300862ce44ce82450a9224d4518848f173208fc4fe430d8406583a099c189026507ce19c82ed032a31140f98085061a2cf2511ca2303e90c263b284210d3242a4984847909be0c244164a81ab022a9253cc54909064b3a4edc189145d26069d0919d26d51c8e4dd872313d524d61b787ac91af0dac3d648c78d4627f2445c83f29152216380888b2bad219e34c940284ff0d845ac4237866a15342bb83610b3e2b5454081f88087263c433804304fe08dc3d494bd07e5219e021823717061ea48468b8e8b4308d45d3423784fe010c4c0823687270dfc2c6839302f508de24182370382152446b89ab032615d42d088a30fda24f41999609118d08de241827f008608dc98a81c129de4e8449e88670e4626b2433c575112a26a211bc86720b2219c13f8885046e4aac2a4897f12f215d42d0889720da21acadd89db1829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a544498ac08723273c563807301fe15dc09e85490b3a2b94618889715260c2c4498832855b2ce406687a900860e4421682ad136a123c2a485670ae2167444b88990ffa21ec3d88c6d02a610ea2b3cae713ed0ab61568a2c885b010c06683910a9215dc2b380ff085a123c2ce8c3111320bf43fe89130f521524636851f28b61652216c0cd00860e442b3848301fe15dc2a48c3105fa24442a4859d11321ff43d4842d28b631b42cac89314bd159e02180cd0722159c5338ae713c9159e2bb854913c6299452d8c6c87231ea42a48567145e15c4156848f0b3a225c44c87fd10f60e4444989b502a6289a1c8c5490ae20e442ce42ad890626cc2b885490b3a2b9444b889914061ff443d88930559159e62882db0f5215242bb893701fe159c247859d1862226417e836b06ce1ff42ca869111262724afe8aaa8d2327245728a8e8b2b0bc411f878c8acf15246288937090603fc2bb859d186222641b583670ffa2abc178823f137d12960549511019910b62a4859d11321ff45728c6d14810aa606680a907e5086e06b82a8815310b4054821b019a1ea45cf873f014a1a542c781410ed2010c348818f0b2a49dc8f780a72bf603dc564841910de1f9c64b84e5094a150c4e8856715811a4621680a9019a1ea405286950a9215cc24184bf9506167210dd28329de086a1bec75f03cf029435393fd173e0e0c0a087690e0e1c3c45e81e7065d086e25f8ab9250603343d480a50d561a9c9fe8b9f07060504021837d068a2d7412281e783ce47e410d437d8a9215c4241859d11321ff41be44bf95724a0c06687a9173e029435586a70b1e1d3c8b684bf252a4e5c487939b0c131c4c30444bf819a1ea4052869527fa09143488952815310b406687a90a92010c2c98877133a54ec2b88879015221f42ce87ad26de149c45d88990ffa12fc1ab95688f5b045c3d68bbd0f9921f60218877133a15c4a9d85490152167444b9071133e248243cc877274e033243bd2cb048624a443b8549090630c41b5895290ef010c4ce885181fe24a23e6c2e105ea3aca3d6c10101fe281a3cdc48314ad1e3653a8c7513811d2e0808743211d1476168825f022910ae43e813b085510b621680cd0f5253e428e878d171e0d5c2b6813f0ece0dd4972872518164b5c46282f7247601ec3a5478da59626ac021899d0a9224a407f836f090630c228ed4ef1356033421694f90aea1474066804329f2164c3c688510a151e362ba89130a92296c28f4723a41255aa2dbc71b2a0910b606687a90b6e19f499a842d031e09144e8442d808603344ce85b70f5222ec2b288bd0e2619f499a8245085a275456280d9090657ca216c5710a921d944e88ac10276036402595f326f210b4b13887e8c13244c4cb80dd12bd16de0668593048a2c2a289c5710b3d12fe67b87bf29be19d4865443b912627d2156c9b302a62892135c57104d50a9e45d8565081509b61a690fe819b152402180cd133a15c40c9826b979a167a10dd22b043508e65f886b90c322e82109c58f07064f6c93b41a9a50a077c16b922a82d70bc485a40cd8426164c06681a902d608e4135927f119909ae0d4816b0086033411c899d090615c43e642398426163c021859304d6010c10980fb0e4505ae0d480cd0472559413688c5010a010c0c48a170ae227cc1098549055a28640b5865b054d0ab6ab288c5010a010c0c48a170ae2084c3df93350c9a10ec2a482a7874e166a136c043035206240668239142e15c421d89f08473010c1098593167208e43e18a788473010c4ed85710312144a0d4c0cd0426010c25f81a9047209b493f8549055a08e652682a7139a1e6c63641a9808612fc10985b7035208e430480cd0f1a1eb42a48acf008615c42cf889720e221dc32d889910c6164c28591af010a321243bc9f321b2291a3d6c1a9097e16dc11c860914361524410813d0f5a0c2c2a485710842475c2538ac0906715c42a48abf094e108441c482184b203a453791ae8f1b164c3df8bbc8c13010c25f8ac8847312fc0668549008608e44e68a17149a15dc63687fd104116de25f80cd0a92010c1568a17149a2b2c2bb938a897f06a40668213008612fc07d85b68b7f243463689388b6f010c2c98545147912fe10981a9019a010c55c84bf0b261f0c5de44bf8086164c25f8545a1b6142a25fc5490ae2167c44c9077112e41c4a9f848321b216fa205c5930a150ab62b8859f113241dc55942a7949a49fc5658573271506a606682a712f6084c02185930352163c135d28d0a1506a61a4821306ee04fc3b485490086164c4ce82ad0ada1f0c99a93310bd206a425f84a120b2102c34680190b96190c31f832f16e654643af8efb222e469c07f8ea91fde09ac48e44bf8086090c494899d0ae2167c44b90710b6d0ab62a485710b3e226483b953f11ae0ab4554848f10f10ab6241824315350a9e06682130a92010c4ce80a311b215c42cf889711321ff443d907714e64ccc63689150f860a9c2c792950006256c4868bd91bb22f5c25393dd097d0a9e1098549008626742b8859f11321ff45398c6d20ee4ccc48a87c3069655cc07f8e2d18a23b0448382bd180a497ca8a86be84db152411cc5710f1903ee2c78383289a47bc93b81410ed20d2c5d38c5104722dea066c0fb12f60624109876900860ddc15680cd29de04fca2589290b1e) (ReplayFast.packedGroup 6 0xe2213ad1bf04e921be0e68e30835b09540d690d902064c5a419c187163d1ffe22f910d0772493a3d8c7b11ae23e940e68f748fc70c4c93647cd9b1e3cb40948e968f7b1b7c37880a48f631ec40e381d31b051ec67e281c51b8107263d881c9039607546bf41c99f8207246de47b59b1e3f9c1f58fdc8f633fc46c781cd1f611eb602f81148f4f35941f58f788f1f031c8b9478d8c2a173218fc52f0a6e32fc18f42538aae094a3a5c57b0e950df63df839106a2029412e86ab06f91e061898d9888571efc67b835b08551d462c193d48e5b0db49b447278e4e04bc0928d428e4f36440918eda8a330bc412c95870c624f5c3078ba0895b0654746435da8b635dca6c41ab8eca41b4412806703561e3a0a8c35d06660e240a8884084d309a4256866f0d021c9c8d28cf482a304ec06b825502a1118e1a88d9a84eb30bc9a2846284e30d441c0872f0ea109a689984ad26721cb43598cf483d707ac3378681291a32d4394932483d715a4ad8913325f21cbc35990a682a320bc3fe815502a209c413a851903de07ac134477daa6e20a48d847518e521d448d291090ebf07940d993948ea315a462e81e522d91d36337868122d91c4634092f88d1b33dc5c5936f0a4e03c2215ccf70f7e4ce48a186750d1a4e5a158c2b121e509763df8cf304b90e4667b87bf0856470c3a983908307060c2c183350f661a643884745a7224442390c1830e424c42348d30d08791a368b68f8e8cfb310c3b382430abe4eba331c55f0f9e16ca321c0d325bd139e78984e68c131a8c055927c8b2b15e49b9456786a2326207dc75101f50b8e9d78cd0843f087c41f835f05c51496408852485c70b8c1c44565a2da2faa28fc729272d139e3e280a5173e0e0c0a085870ed2158488d849b27ca47bc93b815f09f257ec6af44e5a56e3a2225fc5570cb6022463692d3114d129612c829a89430cfc5ed448f86aa1a0c2f1878689070bec60682f888b73f5c6fc84331fdd10ee6548587226e1da409f85611d9649ec8f191cd26f510b609f83530f4d0e962aa83a486fb0df45cf421b85da086c63a442b8f7e33dc1e4835b8b820d6a1d3c659065246d462241ab8e7e06aa1c8c74f22da4e5c9cd435b8d5633d217ec57506d21d0c0f3851517550ab62b2873128f10aa62458b6e854f01cc51041e797da04044414153868a23c2066c073131d02a622d8d7480e7164c06687a900e60e14054815303ce0a9ca4989bc854f010c066807301521ef458187bd0a9228c482c874483cf033403980a90f7a15240f382a70ae21ea43de8193070a164c4de89e711262bdc1569166854f15c44f38a9d20b22b920f3c0cd008601cc054923e82a70e1424e40a9808603343d4807301520aa40a98483133a524c2a487451251054e15480a900e603340218cf703261ea415380a5173e4ff4355899d0ae20bf40a98351272a1e0433a939722da079a0a9c1930a922c6444c88a30ffa1fb428f878d1376054c4e242fd814a1aac67b867d117a0fb499c8608854f1ea42b9899d054e0bf444984830a921d144da89f90cc6289a17ec5730a92120c3a289b515ca2812154c0a9019a1ea415493350c9a01cc3da819300862c1ca8984830ae215241d3859c855302a406680730f6a1ea42a4804313da2c1c2b8848303261674572889915421ff4449916715fd054e17582a88153033403980430152054c24187a9014a1a543dd81930a922c142b884be82a7010c06680730f76120c0a942b1a0e60aa619988b882a715245828745146502a603982b1019901ce06687a9015201cc1548153094a524c24e41538552033402184a507220d6caad87a913a2123c2a482fd0ae2167444b88990ffa21ec3a68c6d02a6224c525435b87220aa405485490086273c5638a4f031e15c41ad4391894a0aa403980a9019a010c1c8848f2ab627443d48549093a42ac2b28ac90ae2167444b88990ffa21ec0a98ac087230aa40548ace86b731b43fe889907210aa60398141015203343d48375094a1d9c1a582a925ca31e499a8c3526d623149d085e923321a340bb8643065e0acc5c342a9a9de010c25282a900e602a407d858f252a152449b85711346123c2ce8913113221ec3fe889702a6265a162c7fb08561ffa156c7fd113241642ce407381520aa415684a5085a47fc05482a9055a12942168a1b01520aa415684a5085a03343d49335186a17a43268357027e1da42a480430aee10ec34686430c7e01cc2478ac901fe1674618889711320d6c1b590711102218c85b832f02da1cfc05384e50a4610f404287e3170e0b1411e8a7e80e72b1c03980ff0aee1da42a4859d1862225c4ec835b06d641c488c832f14fa05b416290a0887702a415482ad094a10b406687a90a92010c21d848f266a19c461a85e906ae04fc56480ff18620d6c1b5836714fe2a940ee8cf50d661df221dc0a905520ab42528979085b4b2c4948043019a1ea44ce85490ada41bc2b790590b3a22644318897110241c42c984a106ee4cd461a85e90c9a0d5c09f876901fe05b4216868d0c8618fc1978b730e7e13942738523087a02143f182812a3211dc77b442d933a15b4837856f0b3a225c838823f0d2605b21c8c0730b390bf65738a4c855b02a415484a5055a559450d80a9019a1ea42a480430722123c4e88577159203fc2ce8ae51862226417e87fd28b6)) (q (ReplayFast.packedGroup 6 0x45c0ef95e515fa12444418b1289230d141bb87c717fa2dcc3d1850f0d5614cc68e914b275a080c95a41df91ae15342a584670922224c3e190db06d62edc40788fb11ae153426e81df13d9124686d89ea88cf137420542fd85e20dc4a33429194160bf451a426b94620ca44fc424d9d820e7475942398f86224a0abc3770ed20d142b487c3063e4d7c11c874d16e501ae035825d12a6026c0668157049a1ea44df9352849b055c126846706d603fc06690db176e202483b87fd0ae209ac1b587a9137e413c618847f13a20d0caf58b9b01a602141488779156d119e126836b019a055c3d489bf04d62b0407f958318622edc40587e7101204f42b884a709c6119c667426b8f5226fc568424d819a1eec0abc157049a0d7c1358bb707ef41c441f903684d7055c12683f721b6277c13543f782ae09344e9826a849b286c46b8907209d055e066835128ea41ac398815720c6093445c88d6849b26c438e8a3482af03341a894750e62055c1af824d11ae2edc2a39071107e275c52f424d819a0d44a3a873102ae2734422888d196e289a0abca1b11ae05562a38ac080d709744a9809b049a1d3c2c989bd00d6191c0aa88d7046e152c43989e882ab15c44ef851311461fb44ed835f1eca21e44db406b819a191c82788d70a2628744d78a191132227484183430ffa41dc42f8a1502aa055c3bb877501a602143268713297e0e841d98a11092201ac31383f68e9f093412e84dd0b2626940664647a0c60332243c0d306d615c426e88d701fe145464f8bbb05b61cfc7b095c32211097612e899c875f196458d425d84ba2792148c57721e6121c403425d84ba254c04d82910312254c1d780432bca191ca7c469d890e2612323c1c10b162f7434a8517916624f21d7c09b12a60ebc02195e513e627c21d7c0432bca07041b585930ed20ddc3e38acd0b162f743d180b918ce0ebc32395970d264eea148c1890522145c4b382910e9e010a28bc2910b2602e4463857713ce145c2a389d90d3a122c648429183120a442c980b9118f02ac2828ce528150a46021858b052254444f981c10086162c1489511118d27de716893293e7152c4f348c786d615dc055817120e2225c6298af91afa2982455c575090e4b3a38ec8c70e39191e1a285630e660ee428290d509ea39c403a80eb00c64f14323839e8b3b0764455832884bb2674021899d0b3a27cc12e49f583b24d0a4f9c7a9137e4e9a4f8cbe31359097604d953b12a616744f289f104ba27cc86d8f2b283927ceacb941c84bb09745f189aa93e327944a989f117c62b4a4f8c9e50b3a254c12e89f121b6413c4f349f184ba560c4f3c36b01564eea3ddc7a9137e286c3dd8a3293cb026c49449e386a241aa4efc54b0a9a26da4d8c54d0a8e26c24edc35f071e441419a89e893b32f8c57d49d38a96151c51449cf94a62b0c56f89d2939b0d7ca4589f88b3b303c4ce41a983520df2185c4a701fe151c0c48577027a122c2ce8c31112e22641859071110220b4239816c9393579406648858ca622123bcc3b327621de461c42d385a61cda4e2c2072acd26fe1a89404936b10246b049b38a962f124d2d2450a151ede34c87b68137254c04d895e92f30f2c54b4961a33a53448cd4959a17604b40938e768ddb35246cb81211a6106a63df889281f7291c5c88aa28137026c376858f0706050407d81c1035103ee4ac858f07061da40a080fb24ee47bc109928514260204915804321f625e43e38901031e2582480c915120209ec48849618f5225824bcc58f07064a148f787690282084c509922b09f22e7a4b0d5e9127a244c19f85730b3e22643fe945b132d191e2b190fb09561ccc1dc930323e2136a11cc2390c8e284a4acc3450b1e0e0c3b4814124ee24148f7944d042653cc509811892a326944888bf51329253e4d28911021a2652490c99512721edc4cc409b813625ea48fcac115a22fd44e8491da51e1a92239c47309c523c61a8849c8ddb026c37688f112f5243e86d840a920f152c2a390db15852416466804291e303341a285931226436c466850a91b3244448a8329120123362b5925925464632321c5631a3a0ecc9d885390c86136a43ec18f0ffa41dc43e8b01172229c243ec54d068604343bb8a630cb22bea376c0cd0dda53e43a7c7a906a250141f946ed93561a8c1b6854d031e4c3a1bec35106f91b763a78b9f239e1aac36e87ff0e563e3a157c5690e62530c25582af21a91a1e082926e89930e0c60a8f210eaa043c26495988a8b15a4343846283bf2e745578bed13c5053e0ef814e87db1534987409b8136254a1bec731112651d43ec409b92be0e142c986ed06a2026c3d48b97093a335405294931226263c1f68cf70d56064449e9395292232b204dc6ed070a164c1be81c101361514aae409b870a0df443e88cd01360332466c1c10b26566c285487d83820e140a08593177a21f40e0899d0ae257a42cf88990ffa566c4898997066a2da21bec385049a064c1be893d20ca26aa45dc593177921f6811887d0fb112763d4948f280a127245cc54d13bd1bb645c81c1133a15c41c293a706be26a42a583370dd922e6a9c8385274e0d7c4d4854b0ae61bb2441c2fd156121fe2c9850e90fb163c0d4c1a923dd21e62a6913c90670d8441947538f524ff4585474f8ea61d3c9d687fe90ef0dac9834389830e) (q (ReplayFast.packedGroup 6 0x26fc12187528083008402084dd04ce01ac071887f08160334098829f0d0e090c1d98f41092e090421490db09720f841bf8217047608b411a93a31e4e3d9c00a86050756212c35d81af009a00fc4da8f4c84770ecc83c85331efe452c14e8b15292a3d7c78e81d31ac104c624b824121b613741bf824305f23cd409880af04763b049378121274603ac743423ba32641ec92b819b9d0e04b46b04131a0f205dc2999193245602748a540e3819a0084133806b0b2604c412186fb0dee1b9c378803b2266163c07186870dba3df4675802f005a17d2071c59302620084133806b048600ec2c786f10dce090402084dd05f2038c93b91ef015e464c04e93b10a1d038e1bf834f270e51fc51b825b27463e849dc823c80770df43eb40218b2608ec13893e3026212e4214826700d609c401d80b1015e08ec02084dd06fe05042c9850f0766038c6128f4104a207a4842802103363c72071c131008213742c9850f0766158c133806b04e200ec11380b1015e08ec1bf8141068a30941cf80e3055e47c4a2384da84e308ec02084dd04ce01ac1c9834507e60dfc0a080a5173e08a4138403b807603321d8cd85251e154a01dc03b00821374487403b84ce01ac1bf803b02ed0e5612c834504561cda01dc03b04b208ec133806b06fe050461290871ef60d1417893628077010426e922b232604c425c84290476059c133806b042e495c43f8d6107c20ecc7a0801b0756212c3f8803b013a07a44e2403b9c5e358401d88531bd10e4e2c989bd11e20332138c6b316b908ee066859300821374133806b04761f6c1a887d90e2a050493b8227090647bc05880af06a20dfc0a09427290a09c48c9811904b60e4a138c56904b209c4a3c4393a6b2532211dc5930e2a010426e826700d60dfc0a08345072608ec05780b1044e55340bd91ef0a62149c3e9840b01d60eec4c643938b261c5402084dd04ce01ac1bf8141047602bc0588227055f0d14aa68a13232508ee1ce923b04ce01ac11f81310b2608ec12c82ad0fa6163ca36423b80821374133806b047e0d14098825b0232017486d95bf232650ac2c9946d0a6653c49aa86a48263119c020404384ce090c035404184ce01ac02182431572267449b804304ce01ac2c9804104760ec4157850519ca04c41c989671eb104c628287d3099218dc0988394855f099c0358345120a118c1c99375055d118e1a289050f524dd42d188990ffa41dc4a888d9127a0ca45c88998847701040218345120a24dc133806b0b2611fc1d884a30a0a08ec1578393846a4d5a157c9670b4622643fe907711b224f44a8857310fa2e4434c89208477099c035859307261f4a098c23b28124b72020c043068a099c03587670ad2194402080e30f0504361f9846281c70d141bf814123e60e7a020c1410b1a099c03580430ca202bc05880e30b26010428840e38ece038c157404184ce01ac2c6837f02f624dc0218345120a4a44133806b021a19443d4850508c60f8405880af08524e7c27b84f9002a0edc01a813108363ce46aa8f430082181c1e6885721920eb462f85cf0bba00649eb8f55051651aa098c0f707c21074032949522e25474098845f0ef638ca231c4870aea57a42cf88990ffa122c49d899517222442098c3f3090e15d4af4859f11361fe42458131132a036448843eda5f21a042e6410d821a0ec63288042821b010c94883f30b26099c03584a308fe100420a85a3112e21ac2b980a708fe15a43b3858d06fe05040bd84f309f2107c211844108fa55ec34a822d0c41010e4ce84630b26099c035804302fe12743a986650d824c5400a858d06fe05ec0e081410a4a1f5c27b8f4d021a12e487d856301d60eec86a8f410e261ccc3958cdd1ece0fb42ba83b10a96167c44c9077102a574c56b89b8876310a41d88f63088211ac7ac43b18bb218f41d8865e87db2c4c2a583ed11da223455d43ed902a2b5c4ea410d8b261d4c3eb858d06fe05ec27b8f4d2726010c28884971eb226ac1f689e10aea11ac489930f021a0da44b443ed8aea07044e7836308d60fb4489452589f21aba24ec26700d616341bf907902f64c54021835128ea099c035872f0e5233740f293950b2629541be867b137e1bec27c84f70a220edc315845f18c61882231c26700d626742c9804302fe4c5400a842906fe118c3ed89bd093a16340bd85932ab200d427b8f4d0c0e145c7ac8ce50a0a122c2438575129d145e2518415081a0f8420b8f5f1e82358459491e5279912762c6837f2ab22e7a231c58d04ce01ac1bf8593008605ec0a0876706a212740f5856908c6164c3ec84f326ee4dd47ac44878916269a0bfc37f24464e1c9d194af02fd0bf604d92cb00d50a9e9e4815c83bf149443b4157a38a018a035c1df0f5201ac1a285f102ad09761a285f082af09744a9809b00d6077c15394f92a22055c12283770f52509426e811701fe02e47588e0b043a145a153c25d09ba077c3d488ba82af0a9c243815727d60bf4a7d4157abca055c32a44878f52137408b848727d60ddca128b7d1666282a243c7a91126119a0efc25d00d6254c04d834509ba24a41b580ff11ae14545dd873f03be0dc412c82f1090e2e345d08c0500ba04540a1829309c7005ca4394a089234ef467241df92520dac5db9071112e168c23f80ff11ae14545dd873f0a8e152c06684dd0b26) (ReplayFast.packedGroup 6 0x54e0e78b791f4d03ee7ec84e11fd903e6269839281d716ec4c740e3a7821bf2035c5bf1311019e4ce896d13f626aa01dc0351d6e13847a1402181d6008401d826700d603343d48593172609044de40218076099c03582410076099c03580cd00ce07043b485930042421c11f8c23134a1f6a010c59301c603ac3ed803b004224dc0e081171d8203fc57440eb8076099c11f806a81c700ec033826700d603342c99245055d019e01d826700d60904066803b069a099c03581dd0042164c03387d3047e038c49b81c10cca03ac6118c0c81c7164c133806b004200ec06680670fa608fc1a681dd126e19946118c0d0521019e11f8544807700ec0664043a50e496a01dc03b00ce1ea44df8043274d019e0df8067136606fc03382370076099c03580e301f6436c71b80f90a8e2bfc4f18afc81f308dc07d834f1c5a44c405394af279215dc2cf88a30fda0d840fc80f701f2096499582db051a2b54a3a833314d903ee4f589e313d9038e03381bf008600ec133806b01c60d3c86d8e3701f6151c1b08afd14be51d41998281051a2cfc5558379258a222a07dc04304ce01ac01d81bf00ce038c71b83610aee38b42cf88b5226207e4451873f014e03dc3f694af2792079407ccb171491038e11b859301c622e40d489ea81c708dc2bb859f11461fb41b0948b1375019e0df8577027a010c01d826700d6038c3b1854b1c5a167c44b90711102019c07c90db15a62a9487b8ac1159203fc0b684730b2903e603381bf0aee038c2a5859f11321ff471680430076099c035859301f22b4c4b290f713a203ec52840f98ede247a033c1bf0aee038c2a5859f113241dc44b90711c5a04f4021842900761b04133806b06de24d49878bab298a33c439f860101ee03e4053806721b638dca5793c903ca291c55183411bfe22141c34067a0ee1ff413389d100ce2942071c0430076038c56989e315a1038e0df804301c6436c0aa8e2d03d5038e02180e30a9a2742071c1bf1c5a24d407140fba0ee0d043bb864d2ba61c4c3fe86430a1d019e0338b9b03da2db2071c1bf008600ec133806b01f604fc1a790db1c6e07ac2a3958315462af43b3947501c62bcc1bc82590e520a340a98f8683d738dc06f938706de099c03581f927762eac07b80a70e7e52bc009896503cb0de40d8959881f71e24021859301f60df44be40fb837e0dbc2bb80430076099c03589cf139619ec2cf81f9261e2eac44c80f70d2a1cfc3fe81e501f6530497c41bf804224a2033c60120ee205438090770ec60d0c5b6881500ce175c31e82568087010c01d41afa0e62c5a07dc0fb138d00ee066803b2a2200ec3d4826700d6224c2c982af07e5054e3ab9108821b10447bf40e38b82170c3884045a0b61ad201dc10d008a00ec44990db01c60944133806b070200840a9899d022e06bc760410d84a204344ce803b0ed2011486d802104ce01ac2c9834504720e7412d81bf0a3207ac1ca8b35164a143c05e8417198107ae08a81b100a250d20dfc117035e132412641af81fe15c44ef859f113241dc135892a821b099c035803b008a164c0f587db073a043201dc04500760084133806b01c606bc1bc815304a106d68b49526835f267408b8b7d1d8103ae08b8ae081c71414a76403b8b261f4c02294c300760d142ef873104ce01ac1b9871500420e7412d82ad06460c9412c810d022e143c071827d01d60084133806b0b2616442348425002606d4352841b1e31038e1c9829921ea55c461c841501c504362c985050946339403a86372b150116214802104ce01ac10b810d070206fc20594ed29c2162c1f0917d045208bc35887a31c5e3c9c84d80450b9e0ed47a084dd184613d427c8f4d1d823c7c305885710ba432440d8c5f075a06bc78e801f05463dac13e8e9a855f07ac28541bf821a09443e1840b04a20084133806b037e565c49489f71c5a2abc51d896e837f3c84117956e821b0944086840a827308b40d8934e821b10a426e8139021a4e1c09f826700d60dcc0df822d044e227c15783b0837f04e4ad9842909ba04342b5813f04ce01ac1b98345295e0e7c61292591c5e45048f883d104523d3423b8f66821b164c08694ed1eb2100420a840d082e3d347af8f411ac217f400d85168273099c03580210b261f4c1ce8569027208b411a951f03ca227c28886a48273164c3e98569073a099c0358021037e04fc9c394af26d6450406981b509b604e20dac373068a08bc11281b507d904e62438065287604e423383b308e2382a09cc5a311361fe42648138890f2474a1a41bf8b261f4c2b4839d04ce01ac01084db021a06fc243822f1f32079428891c12422184cabd451191ca06942e0957a890f0dcc1a2848728b203bca508323047a38d485681a51e31136e2b4825928f2136c117875e89b709641b982cf093b13e45d041bf800e164c08691cb093a08bc86381bf0c262dac2518417238200c461e84c985ce25b224ec487004e392c2d28f18890f51aca4c943487db4ad40f283ec88cf122c677892688c7400c31b43b38916249ca0189a68757195c4534393987e135414c404da5360132157cf6b0d7d05de0bb817b235a4c7214ed31d005e3dfa138c8ad297508ee4ac86ec81c730f407181318242347a071ceb903aa34ca026c033053501064b7832912650086066826700d6008402087a90b26)))) (q (q (ReplayFast.packedGroup 6 0x14d464088f511f6223428985a30a36152c23f869d127e4ef43ee820326c10a8615081eb06da086c04d80730d461e4c47a87fd06050a860669063049509a60f5836d0436026c03986a30f2623f43f689ef12f508e64cb8547047225ea12ac36d00e657a45e4424d86ea15ac1a490c124b2223c4b0410381b6040a11cc3310471086e10d8928847301cca96421b80e657240f5c0f5135507060398ba481eb086c07a895e8207151c0398cb7094e32aa07ac0f50382040a07ac10303d603d493f953a820703d4081897b00e6244caf4912e820703340f5824d134601cc08182eb2b5a2eca110c0cb01e507c62a3833100e6314c56a8899060a20bca8741eb81ea53d44d4810305d615cc94c80732b59070607a955c820725ec07ac0f500e607aa07ac0f5038203340c781031225070696580f4820749dc2b592c123dd03d607a81c1066603d42c7810303e224da081c103127a26a451d89a283e308844d440f584ce033407a81f10472122c11c89290aee26a4aa5893c8473040c4d141f1847e070207ac7c3038203d417b8c508383070406687c31726040c12541c1935207042c780cd02060ddc0f8818f2542244a0f8c09b019a088449b899d063e268c0f884b5100a24f44778328844301cc474918515b2244a0e0c1c1055a257a0e0c221019a26a403981c1133a461411c906311fd08e62a580731489088608192cb02cb059449441039392090c10d895f02061f1c10d95232596040c3e3821b2a460ddc1108f8b0b161e8c39f857312da12dc4944221933a24a44a9807311ae152c4d441039392040a10dc07302fd040e3e3810312264ff404d813b0676086c4ce89371f1612d43f5896d04aa254c4d4893d06ca1d8c187421b80e64612081c2430f8e01cc05c8b39140101ce039821b020608844944103820601ce03990b28207040c10dc073171d077e09e81de82071ea4134908d133a2e2c39f82390436278c449839112da0d9c08182a10b32518cada42a192da040c1b387a90436224cac6816700e654ec6184269855a086a11cc073274d06a61508e4080e701cc11c83f280e70abc10d807303520082039c0730f5209a2157c2392a2109a6a5e809a8473086c12182ac844301cc3d493fd0135086e4af8073843601cc1f9421b843601cc4e494f8843701cc5c741af85ba142a0d6c8951355061605589548267397470884e11ca90376028811480e70374859807302664a4406640738f5204cc039818518f22ce20c2c073047e061449441919cb20744724418580e61ea40998b93030a263c0c5d0e912a5061606e89a280e704cc133807318a20bdc1a587a90b263e2c4bb856d186a445c0b040f586ee0bf41a5856901ea09a4340866f26621cec67a8229221d01ce09987a91252062c4898c35161a1c4c4ce818500e625b449e90d9101220bc11c4073961a267406e87a913460c2c0398191132d05960b28952831724a409980dd0316267484a8569134624f425f898e831703749ba81850a9a15dc0c5896d06ce040c618418b8a9a57dc0c5419184d2263a0c5c54d028e1ea4a6e94a7132e09a4830418592a603740b2c9a31afa24f2099d51101bb04cc06e928329de03740b28171848a24f20b2c7a902664ff44a980dd2506244caf480a50d2a12d43fd882501ae076419d82ed032a086c11084c8826724a40c480dd13920374121892901ba0614566899d0ae6254c349836b02e2202440587fd103a1fe406684b512260d242b582ed0266034c0b29351010a24f419c81ae830b03741218929027a25b412a857312a60d9434981711012061449e87dd0ec626a20c2c929035a24da06ec97b274e1ea40c293fd173e0294a4986150d2a254c4898191031625b47c5842b24ee26744cb80a729ba03743fd871310d63b1420c898e831733dc12a82dd03161c4c8a190b9132d062e1af8ec5117a263c608893c830b4e9c67b87a91252062c158896d1f160abc215899d132e06144a9936f29be0e4c293867506ae1dfc489871301b906162bb87a921e61304404898f0ffa24940c242b185ba24a40c587a90a1e267449b908d127a0ac44a9450f9252062c2ff450b866252b2272d1bf258e057a26dd5fb0a85132641895d889870c4cae742df86d61df20d6c2df06d606b2260c5490f35128e291847888e70604a2e438986c20e22233c3450a310fb63e58af483cf15ec0f343d18b02324213fc18704fd0a86b1982a08767093427243b186ca27d21cac34912090e4e3df868c86fb005ca43435b831a130a199c5a124ed0c8e2a885b6863f0d2446642fd862e0c7a157c5c706b50ab613382fc829f024c0a74073885201ca151c379282d0a8619194a4853b050c8c74291828633a2140c187054109f62bf940c84e7017488a426b9282309c49d4185830a244a12dc0850b3a246a12bd1d526b508e619c8195047109361ab906a84730b7c13941bd837a287a11bd0611bf907e6121895283e324044e041ed8d46270a0f5c17f12bd06fe2458699098106be0ca81f082ff06bc01080cd2aba436c13382fd2a761a7c990817f0ade163c058938f133a064c4bf8965290225d20bbc17b053a05da020c897113241b483b8bed00822aba0d7c1bf035e0d14482890e837f53bc01041afa59600820d4c3770f861c9459c416d835e05ba0aad2e102c9054e0a988171b2d054e0a994d51f09) (ReplayFast.packedGroup 6 0x467c2bb8ff90da23fca2bbd19f0aee1b2c7f845778d8e467a2b4c6850ad115d69148fc916ee185c92784608ae715cc68c8e43038a38ea2b9c5731a26071c688457383a621ba2b8c5711f7207147c6457183a607347b6456d8c8a11822b4c3b5236d158e00c95b72a2e35ea2a6c769020605322a5c5b1238a2f022a4cff3038e3eca237c40908dd151e17d873d18791516acc93be894b0d3425245318536096417c452b9d3604a46cb452989aa1e3a293c7731b15149617c82d705f5148e1f593f08a43103c31b451b9f6a071c15745198622501a28bc55f091d0f8e1f18adb0bf62d9a28acebb1ab2047c74045139d72047c73f45118836453a0f9c2ef03e5143e7e88fe7086637d2143c28721f1142e32b88d1208d14162f785f889931a6454643f18f722dfa1f1cadb09920fc41f18da8899336741f59004898347148898bc0896f02ac9798876896b083434444938a5649a2248c249268d122e2c486632216127a0f0c587063a07740f096072551036e54e80db13b910ae3e48f8a8833114424f440b8abe32721f9c55f19350e9e54f8a12872b0d3c69a81c124ee32248f743938d3629aa1c8c335031a57f210cc7ab16b505be1f583f11fc61bfc7eb41378b060dbc09b816e835f03f40c381af043220fc290954e871b16143e883878aba49421b2c141044e50cc9d1433b8d4a44548e04273a9c609cc35242e393fa157c3b382e286731704a4d42e385c6310a199cef31fca048475242fd85fa39cc76c812d1a810bf617e8e97023e363a17ec127024234aa16ecc3d05ba207c69942dd825a39b47354045a1ce0112066cce318760bf4066865b05b90cc607f810114110ca68aa8baf16ca2c9218fc64d0a5e0c5c3c38b41169a00f45aa4293864e005c149430f997601ca186c7271e5d0c2e3e6830b1ab204ac695430b825a04bc74043038b0205ba010c3f100410bfe069804a804300845d442fd8042262a173c02109250b760108b08856307440e58f74855f3f147d281c31fe90ab63d489bd056e040a154c05f00a21072151c5b10839042e057810a8337066c79a42a1815e27fa148c18d12250a1e284929a84f7358408f8e8684d7042c84c426992f6096e0c3892884af161c68585b284ab01e49c1424d8f8a3e2a11cc589212632f46504203a3da47ba0f9c2e712c907c62c0847283d70cd4921916683cf0e0495441c18ac233820dfc07d0141064e22792b2831f0f2c7f0418992f626ac3d989a282ff26a44bd87af1355040e081817f0f721ebc588417f959e1eac5694103961e2c4c3d98ad081eb09ac47140cd804229a204dcc3302f60c44966407380422682020c7cb1249008601081930082063c01040419226010404d897b048603d40398103019a418c0bf818912c625743db893083130334860808520c60e544ce857300e62d6c0c49175037e07044ca8255155d07062a58073055106fe49c82551265062607a8941074e269a04dc041055a25ec0c480cd02060dd404d824d27560cf40f589530a9601cc64088f520ee1ddc3268d1d1156260a0c4c2ad03120dd41ca809b133a0cf42b880cd20c609349d581bf0382254c039836d0d461e4a0e0c54b00e623d447d9077111a1ddc2cd864d08fe12420dfc0f512ae250413d89a68313008498080cd0312418c860825b1231055602d805f2475010602089a9139225ea020c1eb122626a4039897b02060e544ce804102fe05544ae917512d50556039896d0e86079c28a81be80834e844628041019a024412a810b0b2e089c91d404180e6191c0bf8357118a01048c880cd25c24e3c053895306da1a8c64088f9104e05548d8893a82ab18a449e4103a5960082020c37106ae4dac462876729fa165c1868290804301cc0bf895f0042153403981eb0aea23cc2cf402192260104010895e808301cc02082eb03d615d41b18529135203340e082570082040c1b18575070a08e2081c0cd03820d5ca3a8aef019a07041ab94750e2607cc02081f1020603d4039899b0ae6314a081c0cd0382040c1ab94750e26080c020833105d615ac0398899114620bc3f6838d04d20c1460a950f0162034c0aa41f185d603d451595c701b607c2081c357019a0704a3a8713133a2bbc07a810315fd09ae836915e84d3008407a807305fd07ce0f981c1019a01041c28257004203d403985930fae290a12bc35715de51d20f9c0f5008201cc2bb82eb06624edc422888d18a609fc4cd896900e601041758331276e20fc1c2802101ea03341018593148607cc46287d683e70bec15141c180e601041c2802101ea164c3ec8a42808325ec10182430081055653d8154808325ec0f58575019a080c039826b03821dbc2a5833d0b3e0e1c44c9077047e1dd438c871703e60e5412a8041133907ce2ba80730a96167c44c9077112e41b413483290ca6249c49a8e2d26b61e443508286838309ac4bd81eb019a080c03981c1072a09544ce917512d9070649481eb01ea01cc0e0899d03e633942d1889720da095a0f9c50504d507060f580730c8e07045c480ff134626a449e88092806207441786c703e509ae4bd826b072a102a135c1eb1346265c4948547184d09a607a826b123109561a49422843708fcab1420392a607ac12a82a104d2272410d8375019a07ac1b687650136099c0a080730ad60c7c8318349217e267412692a12756)) (q (ReplayFast.packedGroup 6 0x15fc1b681d9105610844c7417180e6248c48c85550cba1204210834103b204f447f8ecb010a383209ec65d0aaa0cfc6f68642823701ac03987d1048615745d884990b6624a403a80730b0a267405c895301fe0f2c0558b1d1a1a477468b406b80e61f4412182c50ade161c2c28589133a01acaf281710a1204f408d8928827b24b44ab89ad1292266c1b5876301fe05cc253855110120b7c43d8971064609744b1411b80e60b142c2899d01fe05c4121895303b221dc414872c80d701ac03982c50b0a26742c48243125203fc0398509131e254c4d48651132d01ae03982c50b0a26742c485870ade01ac284892900e60124389813d0302263c48989ab132e108496c87650a9e0bfa035c245127a01cc2848073058a16244948073058a16144ce8587048a090c4a9806b1d9656ac08d83ec80d70764a998809101a1ff4413806b17221cb448b42c58cbe01cc3e885090936091412185072372254c4ce80730b6615842978bb9058a0b7449480ff03022454485890d0ca3129c0ef42dd80e60dd46219455250a51349009497229a01fc915825d2b3e256c39c8d2d025e163c1cc8b7a858b267403985b30ac219441628375188651549429497229a48ac12e959f12b61ce474142c58146289c495892311fe55cc16e87630af20b146f1465182ce194232fc0730fa2126c4734655980a56fc42a4653987e49cc58a90d087db4b6402483ed184253f4875828d238109ce13991c08ca341843498dd288eb2c743fb43b18f822e4a19fc33f26590b7e2bc813d10ee02ac16f8809101a20b441384750761191e35292d5238119162f286e08c87022432e843c89f71c1c3c644dba3de02945cf927709f6136a31ec595160518a62ca89a28c4f250c3d2461da0d20942305d06713550f862cc925a85cf0f8417343ad87c20eb21e6c3e107991656313898280d301a44c144898912260a240c48113050fbe1f7898287d30fa44c143e587ca260a1fac3f5130506a619281a885cb160417242d385e20b4a06dc59501b5152e200854a819b193406644b78b0212da11cc0e70471077e2c081de82a306340a8443387de10ca1d5c55507550a9e1a782a68043006c01042a1854233221e4c459079118269c2807289f713ec386429386320a4a1f9c3f300e5102e20580728acf159c03941ab86da06aa162c54f05890b961b6860882a30b940a846078f8a2f02302c5611f2200944234185830a24aa2fdd0cb183e1dfa26ed34b26b50a7e6c081c31add03a64ce84dd25b20a7c5f6917511ee1f9c3a580e8853f0a7c2fd87a906920dcc121839f13460bdc3d59385135117ee34985fb087626aa2fdc99d2a6e202c3f388350fc21d2c96c80e992be03a44cb40618c3e01842c283de8bb72df469b43e793061cf417d807507cd16360a082688a9315247c044c980a250ac8518114820b0bec08282f88727237c1c984c88a470f9c4c1448d891a260a282c43527f50f0e8d98505078511662af807288934cd42fd43cb8796260a10bce991e6204a46c940cf835a2672058c1770162033c22484590cfe0dfc0c7d07902f618740b78c891bc902c6067844908b202c44c181410b1a063c31583cf042d063e33b818f2759033e121852300e61624067837f02f609040b740cf80e6162429180cf244202c44c188490d3e0f7c204840705ea170487a8d62892f2ec403941778b1201ca067c5230162260c1bf817700e63c4c2c4855d212614248dc875d02f602bc9d188ad1912033c120809c819f0dfc0bd80cf0162260c24b81410d3e058439c831904c6187422a842307c618ac31685cc82ef148c0588983092e0dfc04b8099232605da291c0b113060e1e2838072842f02c44c18217092e2a1c98a421780464c520c7ca772a1105be9159193013902c60b780b106fe4a7a0b7c0b10b1a090c17c81f302de1ea41c3807282df0f8403a8604816317f4120824307c201d430080b107b207cc17c86070eba267411a822d0d8210a410b83e70a4605bc61f86ef1e4622c43da87a70c7a176c28684d30c161dc432f88b711821c7c0c7460b9f6a07146c946078d6e330c291460582de17f624c807282df148c37b8d9702de3fba291cc190a4617f47ec460186fe0fae849807287cf0f9c9c08d8707d63f2a2ffc05f24f110762878def086237ca1f1c41d07c6260a1d1c3a3130517f61fa83eb1fb517ee86680028bf311b47a4407b802e00b4103809d028a01ec50944a18f9e1144331430798220c1c25045df95c6177a2fac22b018517c61278aeb04a1177e281899c8bbb0c5c41e90ca85bb2fdc4914131987a0b7409281308baf06cc12345599f5257521e8c42107a1122e2c481410abe1d9ca2a8cd1187619f43e785b30b22110424542d384b20dc4169450b8ab2142a0b5c34502d5173e2b08f9102c2510c02791aa8b7f35dc8b345b7953a2c3c38d8af68b4b47bc02b92768b470204234410586f643fc0bd81052a51168658892e3155d167e2cf8123023e39ea2cfceb5025239ba2ceca350f5628ca2cdc1231a5516662e2960c8b2f29dc7c34433886646f461b82e68a9b1d9c2a645958252048c73b40db9a6204746a440d7953a035c06d45939d4604a46d745918b5a13ca2c7c7390006256cacf8e9883d706340f543e79f9a3f641f38d8a8b171a047ab45839f863e8c0e28dbe8af7000c17d8e948aef) (q (ReplayFast.packedGroup 6 0x513404d809727da02c4073409b80a2026c24c80e681370d3c02891db062216240bd80c70996418c187870d22350146039809b0382039406f9437069e34d42c4830f01ce02d4123808f0626041404d834f1a6a070406f830f01ca50dc07380b5048e05e402884e481cf0c3c2f8409b81ce056c18780730ac2014404d8009012a00b496b91ab05f60c3c123822d0d49026e03980510ac2039c0ad830f27da0bcc27294c70136466491691ab1f2a46740b044e580e62bac103864681cf01cc7c888030136031c462815b061e168c96480e705f61cf4acf8f30862715841908319194205820adc17900e60c3c0ad84e704a1063e35786be82b701cc028830f031e056c18982fb02f201cc2b084e5061e091c1168d62862701cc0bc830f082a094437b911a82b7063c0ad807302f20c3c78b914f2235063e0bc8073061e3324123415b82f201cc04d80510ac20c3c02b92cd0626056ca858711031e0bec6c381291d1d1c46187873c813715842c4809a831f0c4c039805102f20c3c1d08715031e1c4438b9393268e08b46644717a2ba0dec849822d048d063e2b08589012e4b8422193ed018e041c634818e8e2b0c3c17d86848e2301cc0bc856109ca0c3c17d9468862701cc028856102f213942c4830f1a6a3e446438311018e0c4c265863b048e094411a822d0de61be424c82ff213a1cf43888405163a30b4a3482f305821c546828dc31ad636fc0f784370f16297238ac3e51ace071c6bc471185f61c1e6c38fcb18f63f3a2d1cd3506320c442c48561190e3e440a08ca10b46211a31dc5b100e5132e88384cb04710c4e0398f91018e34d418883130b12158464388c500a205e4187911b0c761c1c3888bb507c51c46123822d22420bec168470d88be1bc412847078232141c27b83e680a31c1c028917111423e42383c589186605ec0278311289105e6039871126160d4ca09830f20c607cc401808f012a15840b08ca107060c8418e858902f22bac17c817f040e1c1c58e92a51b2e1bec37b86848e0f504c18782f90e1a07cc0a082ff0a0e1c1c88d80cf02461bdc76f84911ac51c461878aeb049d1c363ae924b0c72141c92d8d628e0f0c3c28382f90e071d740678d9482f322b48b881788e03465c1f146ed8aba4992370c6e10dda40b4ace903a8ddb0fbc1f290248dc3405c80383e9201d1b766908e9127d23a3a35dc6bb1e71197e32f8db68d7f1afc807465f8cbe4042278c4f107ad1afe81293e91b691aee6aa93e91e851ace77a8f51024636d2358cd5116963cda357c6af2b3a2d2c6cf46afa00e31ac6d5436d8b620db2351c3ab25b63152350c581117d102e398840a8d3f11c434ec46b1c451a462a891868a6314c417d45d38ba62b4233ec67d1b2e3fbc5a583f51fc61bfc7fb468d9aa20fbc6ab468999f610d469546879a520fa469246858d0e1a1463583ef1b191a1e7e68d8b27f23f92342cd8707ea3f3a33ecd971fae31ac7f7467598d63cea337cefd02463d6a332cb1d0b2a36ca32fd3e918d6409a1fbc18707ee5712328d12124420b42321d3e91dd5189e7638d3f038a3b322cdc59b2b3a2d2c6d2459b9b6231ac805456fa07631ac6de451f87de4fe46da45159b5e4fe4804450fa9520a64aa386348a0b47741f14475831a0bbc23a44bb98f6355220ec50f0a0a1072254d4cb2205126e28a849b025204746a0449b8b3639ca23ec6270f450b7616e8d5488f701ac31b443d8e6e3e6c5d0436d86da10f479d959d1e8910f61f783e91e6d10be2b0807287db0f2c23d438d8aae31b4969864286db3d0c79c83e51e9d0dae0ee8379210e10ba19fc3cb13390b9603a82e4864710242038d62861b39a473186d51cb50c06235846d1c990bfe24d80728557045c70740b584820aac98a915c816301e405b80b101690b9631b81f883b701f40ed42dd9e9e4fe479c41f983f20b72171c51f07e50b7e2b286a717590b766a88d5707ca354a122c70f0eb108de24f83e283f307e479d93e91e8907e663d93f91e6d07d601783e283b7110c21341d9817202dc02b9454832f001c1e24173860222ba093c727061a356c0938ebc82e3370481e8b4b2061056650787ab141904f636686d50da6412a08dd05120921b2c82a40c59e063bfc3668ef280d701cc122824300d603140b8813d125e255c21d91370dbe1ba408d8159129505c603981710f0a26a20b8c0c5135504f6062806b00e609140b886e5226e250409e899300ea01cc3729137018a090c5d88949017201ac1c6899d2bc60f2c58e8d1682e3031403580730fa209141218171128204f44c98bb1093202e44a4838d0926267403a865307962c742b9929d1a2d04f60ec834100e6155424084210cba04f448b8ecb010a1a420b8c06b00e60914121913719521ba49a091e30ab647140b98c4302e202ac03a83e3187e3454926857282e7525c9fa83c107c5056612280a30902197411b40c5818a046c035824503f2263c240842105ca24f2062c11b00d6091412180c502b224a41b680731886122c0538991127e15fc351848125f9056603982e312a903163b2807302e6252c497891b0afe155432e848108420d041878c43150a240c0539337087a04ec09e886110d220ec0ed886b100a208c381847d08f605640fa86a1079612ec0628197095105ce0b88173058b12044c7417380e6310c053893d0d46) (ReplayFast.packedGroup 6 0x8cc87642cd80e60d4c2b080750a120aec0b042cb80e60d4c98942ad855a01cc03a94590a1253f2156c23f04360b34156807326160b2c28488a905a60c4c91a42d380e614241a98561027e0f8c15185a726324cd4973918c859701cc165850d07ce16c457a42ad80e60b34047823f05ea0b8410d930b06a6161428185072c2222a41f386370b620ab46e489810e0a1402166c073059a0b4c2848313a722517a185c1ad16fa3b7a169c073059a142428383df001e53f2166c073011e08fc17a82e104364c2c16582d30c5e0b32169c07305960bd4170930b0c220b3624f8684859701cc1a988a918060f0a156c0730ac20ab42d8816111221a12156c07326322bd49c8408f811e4e8409f808f0ece0d4c156836b09ae517a156d36b011f01cc1a98561011e058209dc13b131d08de5958b2f1685023e039808f012a200a047d063011d03b62848072811f01cc1a98aeb0ac24634047824101da447c063919d2c021eb4039850909aa18dc11b40ed80e608fc17d813f03ba0de41a9910f0ac20b54167832704be0dac07682ad1c820b2c03a8503059a1e748dd42cb80e6018c28491c4855b01cc1a98561231a081c120823f05f622b411a805b055a154c28485b109aa0f9a158d2f518390abe1a2829a852b567469d41598202056419841a99c7a06a2149c59d14610a0602d90e084fb00ac07985b9233a032c06482cf2c660b2c2a1822b23ce19247614081810201e486b4203840649da09dc48d1345041608282b1055d02b62818072808f011c043c06b1345011e4c783430f56425c47588c910ca238c435906d0cae1d8c2ab813b0842315424286990afe142c854827d190233b421c88390dae11e404383e509be011c05687f3079905b61b0816c84c312244d1424d8862263a121c3830acd02be05790de843f4c2c83041d7931e11fc3a889528113264448a8089127d02ae05581859e2601ca055c24300e6075c1b080ab0d4243cc5db821e8157254c0398499131e02ac40687e903ae01cc0c2843b0486161c3e282ff08fe0f4422982d30d2a1cfc4ce8bad076607cc126828112dd0936838883f066e0e220ebc07303ae0616121807309320bfc23f806b030a267c4a3897312120a54404880d26161ff43f48ad105a62fd44ce850312e9087e4ce824d128906164a980730b0e1f1413086950f3e2eb43d283110932090c4c7829326161cfc0b3830b122a06144b78335043d0c2e4a980730b0e1f141308695175a25b419b80730b0e1f143cf82430e7e02ac10f42d38afa02ac21083ec852701ac121807309321f1423f82950526240c542892f0aae1084aca838d10022554432855f25d10a56391899e8527244c390893c84c3254c039847f0932090c1e8898e848701ac9f0818700e6075e21d897a826f03fc09b41ab9b1236341f2870682f3487c347415ba682139a0a5c0af25fd046e02d83e2820b146c7c1404d809a0f1a074c6c90235039e3e49428819b03343478ce681cb156c28484d5098a134caba40b58afe1b6203dc34500e60bc412c80b500f6141c082407b80e602d428380b500e609743e7806b08f601ec0bc84f709ea2e3203dc07304ba11ec3d4814d016a4e4c058807b00d6268c3e487cf04b20dc41788345047e1654072836d02b60cbc9fb837d03fe4e94073871301d21274a2740e983ae268c7cf945301d2406480284771ca503a60748e031bf611dc6eb40e9886e242c4c98991129604ec40a814b0d3606ac47140e5a53a10f205ac25905e20d1405a810501c902d605a874905e20d14039825d0f9e01ac12c837101d21424aa393d928fa2d241308b8d06164f7c11f80cc81d30bc41a290b50526096401394b90f4219b487f814301ba3e6439b40e580e6097405a80e905e20d1485a80b100f601ac4d187cf04b203941b68179041219b42ca80e71786324c5b884370292242a0bcc24300e502d6039825d0f9e01ac12c82f1068a02d423d80e5020a05e4121c68f19c6039a0bcc0e508f61ea40a6806b134609641b882f1068a16540ad832f06fa4e9426b850c82b7329464993e92b3a2d045e38cb8820b43e4aea40e78b621b82072c3dd087902d6039825d0b5e01cc12e806b01ca08fc1a280b105e20dc412c87cf0f9201ec05a80bb0726039c0a0853d0a6e150405c870b1745039e12e825906e20bc41a2832f06fa28e49d285a90a861c2426692ae81cb0d1405882f106e20964035807304ba1f3c3e4807b016a1a3c67185b5065e03949cc859901cd039612c834506e20cbc12e87c905e203942e08599171a0b4471c93de81d301ac23340e584b20d141b8832f04ba1f3c03582f101ca039e71c824a81cb142486940b5865a0cac00b8295016a1a3c671906116e902d610a85e9096901ee3e487a900d609641b882f1068a027c05194eb29a601ec0099181047e46240b5829500fa284c23382d327ee13642968535029a45c4151929d174213fc2cc9506816301cc21d89ab00e602d41b7857f016225b412e806b0f521f3c4c789a31352195c36c40b180e602d407e80e90162263c21080e512a612dc283848081cb01cc765808504860dcc4d186090d4626a205ac30f125102c60588073087656f44d540b180e610ec12191d48123024404dc18712f50246494805180e60144831830f0ad6026c0b0888f1a6a02446628246813701442c483112356))))) (q (q (q (ReplayFast.packedGroup 6 0x18be1fa85b509ee18bc2c986b28c5f4a9424d46079f524fca0cbc3d907ae17040cb459386260f3421f8647063213ac1ec83d7001e554a2bdc78b1259131e92384c68a2b145480b8d9f18f6401a28ac62f27f20f946d544c79dce3cf40918d9e856f0bec39e857b1d260fa474841938d0e349a063c075018d035e056833e818f031c0c980d70a2a0f9463d8da283270adc6d783f52051035e01a80d7015a135419f85928293181c9e340d78c7600d47998ce701ae36bc81c81290d9e268c75185fd2549035e7998ce71f52064c31d803518f62d4c5a88dd11a1235cc36781ef0d2e00cc6978469023a05246a389bb01ae1f7c4ad40d780660f34189843f0bfa150c27980d7098e555478846979e66339c63d8dd10d7a0f046e785b90bfa00f2063d03300ea370c9f48b4b203a40fc1898035024604a47808ead0a52135401980c70326211a2adc55b0d691a3e63d83e91a4d19b681a83f51b61198e17d959905f1194e1e382e12565191e1e383cd098a0c62317d02d27d236f2078c45901e1187644981028a77187481a900b27f236c2263c53d0a76131a2adc55b03ce3f2230ec61d07ca31ec6d244c7898e490218cc54301c30c64070461d9b8a4fa480f46199dd2567477d44af895e1432304c12b1a4d181e004937e853b0a7400488468c0b04a408e8d448be31a5c0bd43ff828211e40bd805b18b20dfc92a92a6843b05a431340939f82398410e904a80e330fc94d80930b9d00a6014805507fe01c22efc61d0fa9027604e80a300fa169a0a2c2e1028a427a040c9a30f7226a2039c08100e5080e1018072843f087c03945cf8dda01ca28bc51700e5039e073807282b7056c03945bda19e01ca2dcd28100e5039607280728b67194c03942df85be01ca2d8d4a300e507660ec807287630ec403945afa4c601ca250c4a100e5018603080728b5b181403944c9899201ca2d5c5df00e516a686880728b4f49cc03945658aca01ca2d1c60700e516462c880728b3b173c039448b891601ca2a5c54b00e50a1e1438072898313040394589a65e01ca215c42b00e5161ea1b80728927124c03945698ad201ca0f0c1e100e516168528072872b0e5403941c1838201ca150c2a100e50a8e151807284af095c0394041808201ca0f3c1e700e515fea2880728adb198c039443b887601ca111c22300e515aea1f80728ac34fb4039455fa82601ca2aed11b00e5156e5e080728aa74874039452d93fe01ca28dd02100e5142e8fe807285930b240394509995201ca283cc8d00e5140e63980728a03331403944ff996601ca273c84900e513965dc807289bf16f403944d9a5b201ca266d45500e5012602480728997580c03944b7ac0a01ca25acc4300e512a65f58072893b30ec0394499a3c601ca24ad1f500e512369858072891334d403944859d9601ca240d34100e511ee826807288f330cc03944699f2201ca229d1e100e510f68d58072887346dc0394437a37201ca216c78500e5107689b807287db435c03943e78b0a01ca1e8c5a900e50f362d38072878f156c03943c38f9601ca1d9c7c500e50e362c3807287131f04039436d8fa201ca1b5c7cf00e50d4e3e48072865b1254039432b8b6601ca193c5af00e50c4e2d6807285e716ac03942e18aba01ca166c0730c3215749e5856d0b990b2e039855d0c1a485482d86b8856f0fa463d8db8856301cc3d492a902fd05860398c89018e141c26440e181c2058415b82cb059a01ac03a8f0505610b360708161056e0b32165c0e102c20adc58e40cd819e033215bc0730ece142439c800312b6567c5e9416180e603842d8876b0ed20adc28384170a120bfc20a816104ba478416580cf16a50b2e3b480cf006a04a40918bd509522fea0b0c7670ed2040c0b08c4e856f1d9c3b4814d0472414c03a8b1d056318a45a1423980d605fa070c0e100e616c4627814d082e10540b0cb5703a6337a070c7670ed205fc070823902c201d40358f050c52304c5f78123168508e603987670ed20bfc24a80b10205058603980e10a5a05848c685b106421d9c3b48c89212608e428382ff022e0974081423981c2436c296918d02c200ac3b387690a1a456427b817f01c2436c296918d03260ada070c0730a5a0584190853b056208e407085030a12135416580dd0f5a0b3415bc06b1e0a18a415b8c9527d2329a166c14d0ece1da40bf42cb80e60ac4284814d0a062674296816109aa0c8429d82390ece1da40bf807500d63c1414980ff16462fa49fc8bee856314b48c6816100564674a6895030ece1ce4acf82b0856f2cec5a183e5166d08862a1846904410ab6039814d0f522ee204ad31300e5023e03983530ac20b2c8c68161055a023c11f8aeb027e02540398117133a0bd417085b10b4e0b345be8be71dc211a40bf91cd056d0256039808f047e0bd417083530ac20b2c8c6809502c216c415685030e7203cc064842d05a7567c0bf9000859b1ce408b959f10a23b72165c07304820ab411f82cd0c6e142416594d105a601cc1a981dd0ac2313483e918d21da52ca169c07315d6023c12082cd0c6e141c08b823f133a0b8417985610b66161c3ae830a859b01cc11f808f05c20bcc16683530ac20b4c28492030d090b4e039823f011e0b841798241059a0d4c0ee8d63002e4a24104820708be57b420e94d129fe00c457680130aee) (ReplayFast.packedGroup 6 0xb741fa867481f300640768075015a03e401a83e1238a07e207cc0f900d602b40768075003218dc1728d57248e13340de8d3281f303b40568075003203e46a88149028618dc6ab83ef05ba18ec30e8d6082930bec39e8d4e81f335441e680f8828703b403a8019015a26745938d51078e050c0fc8d5707de0b7431d8d61248e444c1ff8d331ab603fc2bd414381da01d40a186f91aa9050e07683c708fe04de8a7832a81f3355424d83ef2bc6355a00cc0ed00ea02b426280a90f520f444ce814d02860db41d980190776051458e80f900ce14b44d5892912f60bbc09b40f984d214b417c81f30e0500660768b1d0152050c1b680ed00ea00642c68b248033131426a80a907a203b43d4814d029203e426283c701da02a43d4814d07a2150c4c784d500ea050c05686f1007e43e41b684d300321a2421a81bf19fa3404134812b18b233fc21e85308033135405480ed00ea050c378803f21f20db431d84d30032063c68182fb05f207bc252893c837f263c05480ed00ea050c378803f086a0fa4682866124d6171c8bd4149878e04fc89a96190a8600bc0df40f9805e03e20a1c0ed0c52050c05484d501da18dc31d82610471050e05480ed0c6e18ec03a814304c236ca0a1c0ed0c5103e626283c70a8637ac91240e5969631ec77940a981ca02a4076806b01f1042e6ab83e91aa503e64d1863700ea098433240e5815a13540768075079a038407285fd089618dc0a0814306520454314915681cb02a40358256807b35846ae803d1aad02a626a84c509a603b403a80ad078e267407c83cd021609bc87c80e505f60be429890db2ac2129418b8b1d063248cc0a480a90796354a054c0a304d217c4160893d056202a2137c0f901c20f3426980ed00ea17f4226844b0c6e00fc58e831e81cb03e408583cd015a267426a84c509a603b403a83c721f20394098873d042e0a5c18c9247029200fc1ee852b0ee22c746b28d211b1209bc4bc43dd963a353a14bc58d180d095e076849e82170f3426284d3078e30ac2dc8783278e0c5c004937f063103e626983c704ae03e42dc8de119161e0a07cc10b015a03b407c928905f61cf403a851f28d103e626a84d301da01d405683dd05f207cc07c88890cfa0d3414b831b064a05fc23ec38d08f90f7612b83b90776042c26a84c509a609641ee829b0a2a239461f8017049e4bc484385412219145661f867f0a290f760768075078e0c4418b83dd0a9605fc1c68bad275215922a5c54b0cda15bc5a58dc48a9741048158c7b1b750f7605680ed07ba47148ee959884af042c05680ed21f2152c17d8893163a01d412b84051b8a36ec1ee856f87d219b22a5c0ed00ea039439e90f9021602b428f80ed28d1095e12b817e8a3f0f74102cb1d1b1636241f48d8c821702b426a84d301da01d431b85e50c6a496c30686130b46042c87c926b040a039439e867d02fe1bbc2dc4205878e0be429887e3180a05dc195410b81da18dc2f286350c1a496c30980ad09aa134c1dd86ef040a0bec17c85150a625584aaa84a50fc6091c11e810b036914561e392f1099f16c4195420581da18dc2f286350c1a496c2d184d31bc205fc26a8075099e145433e820525124c7c0f9451580ea0a6426344cf81da179431a860d0c6e134c6f0925b0b4601d407c84c78e7a05fc33e41bd8c7a03fc0de449b8d6256746358d52867f0c846418662854b3dfc170832a84733a940948f4e831f362c3048d54825b04b4749812f1cf904b6094812d1e5105a66ae86051a5903061da8438807f05a401f80c1031e0a9488e82e12b0a00bc98e832b018205a401f818f054a56140198239067e1bdc130433f9d4e04a47a842a581ae08e40b4803f0182063c41b8ea102523d1a11cc03f0182063c0b48dab1b6a08e46e5864508d6371a11cc03f1b5603040b4818f047200bc06b958484731ea411c82e101824c741954239807e03040c78169106e49ac88e802f1a0e001c0048d2b1ab2437c6b44169818200fc0b48dab1b6a0fa46de416982d20fd45a5902c82d340ec63d9024818300fc060905302d21452034c313079a01a20b4c23906260f342da812902d201a695284d5089e10fc034831884733d1c63d8f5a82d33aac63d8ea0823f26a43d589aa818303048298dbc818300fc6d585b50c46145406085fd254a126c06b80cb86260f341e083bf001217142e18f73084e0c62060c03f0c46145418983cd168e36ac2da849f089e10fc225854300d2126c2c8833e80d300cc06588472b4d00fe2da803f00d2030431d811f168e372c92391c519ce126c0b4854b0c9e371a0b4c313109a444c0078007015a4a9c07791cd108d047e92393f90cdd0306034803f0a3e15ba034d14f00d1024e21782e1013d01a682995e3015a0f9c8718611007e0cac22c82e100d231ac7de81c50c6a179c00c40699ab2372c01f88db1a8201a468d8f4b246e13d465182390c6d01a6053816908f2289c1d1898e807f047c31790e3098e191c7e0803f00d230b40e48fa9099e4bc40568eab1c020f5c8ee8c5922264bb42fb8efd1cc2024c67382a5018201dc40c4647832e131a317c11f1b3e36f40cbc5e52bc643c400380ad0789047e08f8d9f032e02b47d4862321c630b20cbc5b52466164c6da8c591a36444c2388dc6823f0fd4263862f246616d42c9819709aa3a9c08f92471de9)) (q (ReplayFast.packedGroup 6 0x32c137813102d233f46a58d6102920be43b881ef210e29b2133c325062e306c14d959e815317f417f86f5015244720ebc2ff00e902ae055892900d6026a055c929015626ac2fe81d68233145c7db8f6e81bf1784133863701da567c2f285e108be178c8ec85e72b5e52a431b80ed0b4e14fc2a082ab0496094404e846709fe037c21d8639070e046413642aba3ce032491e426d86162672126c5e10bc617942f38f831ff63fac126841b1b26268c0e286c71f6a3ffc11782ca849b17942f18fd30bc209347fd426788b212742478250842711b470741d588da385a0e5cedf1e0207540e58d471d9e07a602988a0823b048c08e8d2e8253351c0948e7483bf08d4300419da7824f3c3ac419988e2391a0b9c46b08ee3922049c0930f7a0e1c4ce818500d6024c1d9838d048e19e416f811703e60be40adcb7d02b502965be8aac813f0e1c910409381260ecc1c6862d05be027c05295f10d4e32d4164409f87660e34049862d05be027c03581f2813f0ecc1c680930c5a0b7c1c38117030a0bfc360809f00d60be476c8ed7081e106c7698d370bb2006c21883ad0dca091c4278edb03d251020adc2691d65027e1c3899d01260ecc1c6862d05be2df2049c0930766061404f80b903320e1c4ce815b0e7e12a45be870b0555056e035897b01260bfc1d9809f070e267437e869501da06140ad8a27129a20cc0c3817282b724a407f818706c2518a049c09f01260ecc1c3899d00d60e34076818503e60b7c1f080c10e7e263c39e85bd132e24a425380ff0afa423c44388112b8a2b440ef8946813f01ac1c38199013e12340ad80ed030a1da4164821304da044e39e858e813f061403582468127024c13382ff05b1024e17f82d905fe0ecc103819900d60e340c2809f04d20cac2408093283e0cea04fc2ff076607f41058207091a0e1c37e86ab0d4e0e340768769028257c41c191e708fa1c3c39c81130b9a119482e809e833301ac0c28199033a050412381fd0a4906760ce819884cf1204051419d830a02e4035876905f2091c1f082b50b1a1c2c5c0419985fe0ecc1c3806b071a061417d82f9048e099c16f83e1057e0b040f4819d23de02e438582ef082200041348e210b760662177c0b905dd0b662178494859347bc91582c880bf01841ef805f05b110d62aa854f13310f968f8800281c71ab407143e1876612a20a1c57102850f760bf84048113263c49e865d011224544958ad10aae4ca21eac2e108be1bc419542ef8e1615ca085c10b05dd0eee24d86ba85c71d7430a87590e1e0b3a16ec2e30b7902fe05f898e8217042c5a583f51e89050e7a98d6682130b740a1868c81cb039408442ef9e8612ec7a742edac32028423442e58006534402891a085872d84034426f8b3e31ec2894119822e139c08c41ab9df60fbc781412b83f209bc094812b035504260848d3a81cb039477683f51dd50ade3069212856314b42b085ce854b00bc01984688087010c77286431a79010e0218b4b18d63b8a14bc6191de10a561ba811684df04c492386dd03f204bc6948d2307ca349212bc423084a17341ea8012808f011c4d54239822e2df406781bf87263c220ccd4b7217a06620acc637081e18dc19681590c6e0cb40c7c20f0549056624983ec826b163c176895e822303fc0ac404585c2185c02241099a7e0fa469e40b39f160bec263405d803202cc02e81bd07ce0444084818f026a064e21782ad0afe06fc2344135816649740de801900ba13dc0888109031e04d40878fa912b605ac13491c1057a35320c7d2a50a52189401993c925c2063a09ac193026a3a7c5a58ea4837f00bc22383c5278a1714161418fa636173a096c12d031d04d60c9868f07ea3a7202ec0b324ba00640de84f700ba162422c82e111a60f048e58987007e4d241e0854b02fe01ac09a8f9d19c501760de84f707ce017405980191f520c9c0df86bd04ae230c2948299047201ac059925d00323ea42b68485026a14a414c41bf864e06f427b82ad0166497400c91cb028213cc0df8257873a0be20dfc05100660f9c0df82390ada01ac09ac7392b3e04d211cc95b056d06fe0a080331f52562414c8c65077a111478881bf048e18041169468837f15b41ba83452af106f600c850c82e308b430041358c5205c202ec0b30032194c01792b32472111c1e285c522de0ab402e813508aa05dc08b41358282045a02ec0191f5213cc192831716c24f1414d805d05ee51a2059d12b248e0f8a021c2951a71006600c80ed00ea034c02181bd07c618ec059813502c70294374951a826b058c059c13501a603b403a8043003206f41f1863b016601ac56e413581a610ec9da8134837b034c05680ed037a0d4c26041bd81da034c862816384d204d602180ad01a60064076807503f2154c3148d57026a06f2021c0d3071a02b407683c70c6e0ecc24a86e30b462eb402141358c761302059c0d306ee12d41c6944d02f6050428483530ed202b4a9082c118e20d140b180b281f30bbc4bd40479226011c4d440d381f203b458e81bf1356436c02880ad133a24a44af818701fe0bb44bd84d901a6135c09a80490fea26a4836806b00a224a462a89a2837f244c07c818d12f603e405693b5099a122c0768b1d003201d44d589a9008e125c31b862913461eac6e2863b0a0903e60768b1d01f106f633a82dc8287) (q (ReplayFast.packedGroup 6 0xa601483fb0052011402a802d065a0fb48ad85330a7e072c30f832d05c20c8c14e82f923a20bea0e5c029008a0fb4299843900aa00b419682e10ce6027c191829d04a10156014840700520fec014806b008a00b421c958f08120802022c055008a00a40e5802d070e4884100cd4d03df25ec0c3818d125201444894045808a015602a88a0808b00a40e5806b005a0e1c9108d63073a0cb41c392210ac6358c1fd82e1080a0a741c6804513461b3436a8582833f0b840cf41cb880e00a20cfc5cd20b619ac31840d1846e067c62081c518c102761348d4c805b00b41fd8028805b00a40f7809d042217041e783d3005a2c5419681cb026e316c068804900d6527a068c3ed0a660cb41ea8250805b2fcc19684390b4e1e5c0168b2d084a069c0d2801304ee080406882b9052a0be2108c029065a07bc04e81cb0b9a17b421c838707be084409b953105120254adf41cb85c2072a0f7c32d05c218441fe85e70b9a072e211905b162a16a20d0c9a303e615da04ec09d00520cb420483fb070e488409b899d04a21b0404981a1087207240aa90f500a217042cc83df05520b540f985270bb600840678fd4834300a419683fb026e16cc299809d04a22c541ea409d80520fec1c3809c82ab0cb410e8438813b0cb409b85b3084614cca98806b24420b8424c856d133a527c21c90f5005a17042cc809d07be2e8418782a90293033c5be81ca826f082410384388053055409b90e303de557c0a48029248e068210ec02d01390686a1a841d00d647543934155805204dc87181ef2abe05240358a9f002e2134003800f22260b848e292a70a1242b412b4149805207bcaaf81370292001c472803f225a01240aa839d00d608740d0828909b200f210ed0630079076e2e69151034905261ce806b2abe005c17083d907b60f9c2c480ad0b822fcc92384eb07fe076c05e814883b7136401f849d2a8e00f658e93b5007900a60f781370052438caaf81db238a491c16a81f30d0a00bc31d824f04a236145c981e70205076e0de924703de0be405690e3238a076c10e802f049d087689d824683df04dc87191c5248e07bc03a946905f2198c0ed837b05dd07be09b81bd09d60f9c87182e100ea51a414e90e3154e491c26691c50a120b84017863b080a353418c8149050212742b982930c5208720edc3790cc504de82995e307ce0b8409b413d8dee0caa014c6ff0052438c170813d0c2e444c42681ef07ce001c0ed8267154e358c13783c50d7a09d414d829d873a0caa14dc2e121c6358c553829b0aea42b412882290a490a6e8718d630dce10148e285b905f20f840bf427580520ab48e990e3154e444c17092a684df0f9c1dc87ff095629dc22a42678be63ea487a87fe83b7444c0ed80ad096d076e01490e304cd04f601490e3027a076c133caa70b25076e09e8019096d04f605580191f5102ae871802903b604f41708d6301560e7402e83d11a9a0ffc13440ab85c20064055413d802e05342b187a9027a1bf44d141dba1c60b8422282ad03b507be2f5874083b700a400c850d1f522a9c9534129870e081208ec11d0251075e27b8116838317a427d41bb8c16244a0dcc1770ba105a631b810882bf1b1401f40cd8c6e4a740dd81b90b824e440038049078a03320a4c3cd08820c62098d59f0f6104ae39c82e1025614e413a80cd089e3ccc01f959f0c523e9470281ef1279033639c959f019904ae1e6863b01c20b84095803f088202f42a1412b8e72567c07082e1019a10fc2a1831f19ae31ec65840cd8c5240c480d93e91b8102a61a9875d015101fe03f822703b1032e1d289a88157162428640a986d60db428480cc812300bc4d14069885e04fc03482a5012a58640af83a9087901f624f802f85fe2c7401740258b3a009463793f508f100be17f80750df601ac01786b705fe06f49c9807d03e605fc17c8d9680fb00bc9c980ad06261bec03586f30df217f417f85b90b7a1124902939105ea04ac8458130805f01ac00c80cb012209a40558313079a038403e802f03ae0bfc2868e1f01de00c405482ff21c6100c6a640cb812209a4055807d005e075c2fe82ff00321be40fc876d00125742048c01903ae00bc05582ff0a1a032c17f86f9012207e2065c13f06260f3407085fd05fe0f6c26585c70eda076c14e40ab80fa02ac007800700325344077800d062617f41a7824125ad02a637c81f880fb075c05585fd05fe0f34189807d015204c4194831902d2003489380cb21c6471402d814882d30f3403e82ff0626075c0548329063204c405590e10196438c8e2884d0293030c17c40a985fe052203ec2ff00321434258916f01560bfc0eb80190a1a13b40b480a902620be417d81e500fa004a0b4c4b3095d01f603e853d0a720c4c07080ab05fe020c3a380ca80fb01f405585fd0482028a03ec313079a038405481d70bfa04fc176815f03820034008807d0a86151c277811481530bfc0548149a48e032e01781d705fe1be406540a98152547c01781d701560bfc09882f90df21ba406190e3019709a40fc40a9aa3e00240eb80ab05fe06f418983cd030a17f427684f902620ca418c8427224e172c2e386490eb60de415f823c805f1bcc17f85fd005e00641e0402f83ae02a417f803f04d217f487c80ab000e00cc01780e10c760c4c00c93d1077e48142e083db04ce) (ReplayFast.packedGroup 6 0x2ce0de854d0182093c12881b3036208bc8a88f210b9a0ef42f793c51ede421c3ea80b281f706f402b8015005201ac02cc059018103a6035867f0bae4eb206fc1430ac62d2c23583e91b7d03060f982f904090166085939304d1015e02b8059037a0f9c01780bd85c204f2039d59d1b41015e31b80550c6e0e1c19682e100ae183c24c875880af18dc196852100320b8402b8745009201cc1ce829d1efe0564a4e40738c6e0e1c00c80570a120cb429080bd002a0b8407d837100e60b54261921108c63dfc13e82fd0c6e0cb466d8e35024e1b1c4d1407380ae03ec03980190e8a01242848637070e0cb40748015180a037c5c29211067208fc060815881bf006402b80fb00e618dc1c38c05233a1364284832d0a4202f4074801508c6169c32a853f047e07f41a3815904920306139839301bd01ce00c8637065a148405e80e9002a0b840bb8051099a12d4001916f119e01cc135812d18ee00dc2a187e51ada03044d140fb8032015c3a280490c6e0cb429080bd070e0b8407d817700a2133425a83752456535c0ec832b047e0e6c0b792070d16118a07dc0490a12006408b899d019e567c5be8f0c80af142471a8637070e0cb4074802905c2119c4ce80cf020a0a7402b80fa820b2674196817701f7045c5be8eef1e1211ac77c4057868a133425a8057282103a600a85e701d2148431b863122c20cb41c3860f22f204dc02a8463034606949c483390a1201241b5848b08ce301462d823b19b6268c4ce80cf16fa1b3478440e981d20054170802f00b200fc0de86eb0b1103a600c864d22f2118c017959100b300bc207805881830cb4014801507c60164170864d0d8e3dfc19580c100aa037e00a82e1093238d41ce88b1025e0a7a060c32d002a0b84352829d065a00a400a83e300b2015601d82f905f609641968015049e09441bc805501323dec047853f0b52083c2d34099802a0b840a08541102609a43268b2508c2081c319408f849e0de412c8f7b0a42034201dc0150076093c1288055011e148454f8d6301a2421c944408f8076093c1288055002a00a4076832d07c602f463b9087011e1cf408c858e80ab0de4196822f045a06cc0d89151029e19cc2e680c1076a026405e85a7002614fca5a403b83e6093c128803b065a005411780551ac6375406f824c80ab00a400a822f00aa0cb41c38235040e04dc10485690a42469446a89a30a4e0724067846d0da2399202acd891f5607140e68f7925723f6a01dc25103e60cb400a8029007636247ec8fdf13461b2c3638fdb1fba08249088f79038a3eaa01dc1f3065a00ec7f4830103e60944127832d002a08b44588137041214840d0403b84a2093c0f98015065a11ac0b9822d0a4e3c8c2908136802b00ec03a9459002a48041c384c908f100ee03a803b002a072c170806b048e19fc02a86e7021a0caa02ac1cb002a01d401d8055240201ac12382690cfe00a43018137087207a411b40558396015402c40538302243201dc03b00ea104400a81cb05c20cac2498f7f07f20fb201dc01900a601d42088a99002a072c1e8803b284203a4127942128b203742298737057613649da40e985c2093c125829d026e3c6201dc9a300a62674a2c80dd002a480454c81cb0052093c125835320c602ec9da803b0e1638ac3658e2680b318ac316819e80a70e1c03a401580ea0e1c00a860100ea106c0e588ad00ea227c1db85a90a7e013c91780ed04e254741138235045a00541bf805102ee050407480290372495c24983d500a6188488486410b16567c0824053858e482c1978299073608346458358802b5194a2c80dd01d201d40e584290836104407d823f0292014c7cc822f2a3a22849178015083a0004b18812103220ccc0e88e931be63b5c7e6807700b2212ca5b4121883a00a44ce818f024224f40ca817503a20c2c949895e82eb11b4238902e824305d40e88e090242384a0bace511c8a383c0ba8e46831f063c0e88ddb1be213846fb418f9c0e37742708dfa829303ec11f806b039601d420d801928b2037407482e1029231fc0008499031e0b548d187810351063e229826d038607440528ecc8293516406e9495133a10ec26c82bb0e6e114c0a440fb80ea104420d945901ba03a40e58029133a077401188a11f3203ec0c782510dce390499581f304ca05cc71f418f826e09a478c40fb81f6063c12840fb933a061410e86fd04660b8c16a81f304ca03ec1098ed681f7138407d846d1ca109965be8ed4843b06149d686df0c423904995875c83bb01d420881cb0b52124c0e58075082216a429f845f168a02f420d801901d2516437885ad04a2232c13494770ce6083478c82990366099411540e9a8b201d40e582e10032106c2088387017a0774035823f06e60a741ce85330a6a0e340bb83ed01ba2284a4a805309b2268c15d91f10e6e08a422980cf01d107760e58075082202f417c82fb043a07740d98266817b150405e85a683bb0774120825906f2421416b85df09c9099e2e080750822106c0e5802904a24afc356826f0f32124c13383ec84df01d4208841b039600a422f8267915a095e0f782379c3a386c2368b62843b0bec17c825906f201d41c38411039608741288185275a1d64848845e843b421433994708423005c94493ef187d072e196807480ab104c03a404580e641d2016c46d1ddd)))) (q (q (ReplayFast.packedGroup 6 0x6e278832a800b007c78180051df6006c196801c803f001477d801b065a007c7788c7b0396352200fc0051df6006c196802921c601bc7688027038e3b2200dc0051df6007c00d8f03005e2ff45ff80ed079a0c4c20b8ec11a92036c0978ee100463b24144803129fe0884213937f224e4ab478385b91e163c3c36185b68047001477d801f082e352400d81d31e05007e002807d1df5007600290531df5006e0028efb005e105424f4005800a3ba400d801d0bca007c7788b4b1a92035c8b2401f803a006c00281971dd1007600d80051dd23c0c1fa83e91a9249c4778401b800a00b47744005803600141d0847f18d60a5c9188d48803700142038ef108d63c2c00d83a108fe11b470c86e5046a0b2a00dc03d000a106c03a803c800b001401e847f03561024002803d1de211ac2368f0b1c3208d49004005800a007c00d400588fe06ac1c384291e060e846ef85a9003a46f421984251096213c36587ef1e1603b401180390066386403b808b000a03540a394cb1ced00ce027811a804749e4778846d09a2386200fcf030d963c2c3688f0708fe06ac1078387003e56fc93c84651de211b470c401f9e061b4478386c10d963c2c107803308fe06ac1d0801f228a004a00fc47f0aba3c0c3688f070d821b2c785820f006618fc3408c350382533470c846d1de2185c2ad8740803711fc0d583a10036007c01f82550aba533200fc01b1e06175423f81ab074210a4173887521920eb400f8e7708fe008c01fce1908da102477840238046013c03c94cd0a0202da00dc47f03563c0c6a4803d003610a48a98c3705cd00f66a48c6b074211fc4c784311e0e0e1c05f803d1e060f8c91081cd1da100f620386db1de211ac785403382f2028a016c4111d82103c78183fb1de2103477d80ed1a92036c09780331dc200b417083b508da0cac70c8177007a1c048b4921a807b4c740e98ec90512334a016c28703a63b22014cd490052036c760402988020b0c9fc8ee8804b0f9c2178025061e153401d802d0aba00a44c38069020618dc29d402d861e15341f3842f00760094056863b005a1f545f0822302d20f8c8d4803d00860e4c091865f00e636b201ec8c5274210bc09f92c309e500ee27b83fe805b02b41f38637147e16948f7839507c6064c0839106805310642ae4015805e0caa009c0150052015c009802d0052015c00a801307c60cb42ca8017037a18ec29d803d007607e458e8b41276a038426683752756164201ec63b0122114421d811e807700a400a80570026005c1f1832d0c7614ec0fc81bd163a00b42ca93b51682038419684cd096a164411a844102be36fa016c09107c5005e1f1832d0c7614ec0fc802f04a22e4c081816304d1004e02b8019002a0b84009802f065a113c21f844d079a12dc07081bd002e09447458519062e0d3427982fb02f609a48e040178032004c226849d2aae0cb4161844f23b606f400a803f01c212dc31d843f005e015c1708017055e0c9427984cd0079005e00b8013089a12741968019096e00bc02b801500520bdca34812b047e033200bc013089a127419682c3089e476c0de8015007e006425b863b005e015c9c9816b29ee00f2009c0570032005400b802d002600ec6b182f129ee0124098403b81a230fc94481fb05e20e9a009c017011e0e1c1708013093258c2009c017005a0dc404783b5002a015c0148a87003200ec1168225036606c411795a314ee108c32595e1278a284c22b84850106004c12f8597073204d201dc0170a1200b4035808f076a005402b8029150e0064170824b01760d1c2d791510e6a568c0db93c50076318c03f80b929e612140bb84cd22e60a7424887492b3e2d3c62481cf042d00ee035824b0a1202ec1b88057002a12d4598825f06fa268c1c9870b061a0e7468a402d802e01ac047838708a6142401d802d047e02ec9ae899d096a08e2016c03b002e023c1c384530a1201ac014824b045a12d408b899d16fa06b470b802d1df100ee00b808f070e114c284806b076a005402b8029150e034402a8373047e30fc6b1856311c20bdc1ce8d4d080a00ec1b283ea8077358c2298509022e01c4024920d007501c64ce81110c4e1b544d14055849602ec8a886212b4500ee067811c802f023c02a803b00ae005400b809d00e2023c049803b0052026437880c101721c2c1348e2b0d3a2daa060c3872c62267402b80150052089482195a3036607cc17c80b3822e0c2a04cc071002e023c0498057016501c600b803b011e0ed402b8019002a0b8466e93cb059a237400786e7048e17ec105923d0e6a09a429891c0802f00ec04783b5003230fc944867f069a01c404c8ccb002e43d41664017870e024c04c96310cfe005c4ce802905c243d40fd824126fa15043858269092204cc711846b1c55026600b8093002a015c0148a87070e03040ed81fb013218843ae8269234e50d2060c67f05c21b9c87a84ce8167005437e867b01d205fc17c8152807705dc00a80570052023c543801905c20cac059803b189a0be41bd852d02f645bc0a240b385c205dc195808f076a005402b8029150e0e1c04986e70de20ac43ae82f90166358c31081da816705c49ae934708f1023e07d81bd07ce00647d48057002a00a417080b31ac62a9c14e82f9011e0bea059c05d037a0f9c17080b3053a04a407281250215) (q (ReplayFast.packedGroup 6 0x6f41f3802109ee1744007801900ea00bc134800707b6213487885c102120efc61f80aa800f09a4871800f00ea0034003805b00e2121a007c2410041002601080090482003a004c34f002a00241628075005e0bec39e8b1d1b15003e00a842f2b72002403a801500a200840178019037a44a42449183001e438c42690f1238a13dc72080c300360be4342400f8012005400c912900ea0144017803e8013002400782fb069e00841208015085e56e2004c00f05f20bec12c834f00420904004801500a210bc1c383df21ba3dc402687ac801f0024028800f070e00460108379244200440da85ff1c821942008d22100420de40c285452346186c122400f80120144010818503e60e1c5af81d704d900261c3804100b2003c01980510042061401782410072002417d873d00461b9411780110b320b8c0d18c0500da358a008c51d0a89002601082410082016400a8051085e0614017834f289200240088115009b4684a55401184b20d3c09f8021030a00bc2a28f71045e08ac16e817f00e500261a7813f0b3200249e482a71cce02848f581f48013002400881e280730e1c0208059001e0054028813f00420614017951f22d25194113822d036a460c2a280390b3201a417d827923e20a148d7828d009a0cfc1f14069a89e018e00c80f280b304fc010802f06220c741908379090607cc11882330045003e0108241002a531c217800f000e006442340338f520e1c4ce80510065010e4ce88511d6501064ce805100d100ce49483f712f5006e01082db234607ca00ac021008206140bf8014802f0f9c0de802f1a9a104442c8f7f0dbe08da00ac015003214cc01783e7037a311c00b83d1004209042d9801b00663e6400081ef097900ce028801507ce00641e88533005e06f46238017004209042d9806f004210140a981b100ed005e01786ef23ee3dfa00ac01b027e00840178033002a1ea437b86e700b2005c42c8043070e13dc27a84eb029a030c22a82f903e61a12021c02100a206144ce8043002e216400d80150dce008402c8e410dee0de411e8315012a018c32882ce80c70bec1448200802f006c00a86e70042016472086f70066025c00c802f00f20de411e8315012a018c0de8017245e058415d932b0512095a00bc0150036016401086f7048200bc00b8c3f0ae6158c236814280c70084a5783872c0201d403191a300ef521417d4059802a1bdc0198097005e3e6403b81bd21c6016203bc0150dce1bc40108225208600cc04b8f990dee006400d8041085e04fc017838724420a8c22383b500ee01e409c81b32b46458c1314079805e0be40f98022802b10bc00a4077885e04fcaab84470e1101c60de802105f20becb00815703c900ce00d8041085e422400c8021030a0bec39e8739005e0b4cacf86e71ffe3fac2388e4e8037006c010822d00a245f4217802f00e204f400c805128ca45a4a8f8021048210bc0178847230600cc02d8c3f01bd01c600c801b004208b4118805128ca45a4a8f8241085e04fc017838700e206d403b83e3187e211c2238079269a03442a140798cc6358a03bc02f085e04f400dc01b00a245f401783e71efe0f44a3781bc80370084116823100a2547c37886ef11ca006c1f3805122d2547c217802f003206f442384572999006e0289465008200840c2802f00ee0e1c0bf801a80ef00bc33b866b00a25194217813f037a06d403883e3088a004c6b185c922c6198a039c08d199901c6140805b07f6460c22e406f933a01a60108185008500f61168020807700840c2802f131e03e40bf845a8043008400c806b00a200ec049897b1226265c19a8474807700ec00c806b007a12340bf403d80d600f4010805112f6244c4cb957f08e900f6035802100a203b44bd8913132e199c07c81ea807701ac0108051007a00ec07c8019070e01a44ce80f7020201bc489866723f6265a037c177061101a600c802100a2015e07c804f92f6244c1c88996807700840288177005e01d40a6804f0786015c00c81bd064e05ec9c9803b06360c4417c81f30a4615642c74057804201561e1807500a200bc00c81bd09ee01749c9810705f207cc291858f22e63ea4287404f80ea00bc00f81bd021e0be40f9867c807b024c1d995f1003e13e40de402180d609a405c802f0042024c24082c50e163892010c0b9009e28041238019005e1b9c37b8021070e01d4084810b1f5202ac01e40218de21b9c05c802f0d8206f43858e251c5638a434f840907f6343c0108e20809f05fc246824680870be40f9875d016500fe13483ba807b00bc02e801900d64a943ef85468073057494b82fb0f0100c63d486d5018900b61c38024805303fc0b6402785160fca011c0231fb205cc7f44023860206647ef401f80ea006c00f85c9005e004c24f401f80360c4c017814d000a18dc00f853b003a008c0138b55093e0f5c1ed80ad0996003c00394cb0886211a013d3f9024615aa011cdc502463d7a00fc01b0586007600280db04f5006e00d86230a9600740118dbb07de3694311854b003e3ea4871840480470fd49fc90150c0e007e05683d6803b006c311854b0c3e00741fa81cd1f7d0076311854b0c3e17246dd83ef1b4a023c87c840480372c746dd8dc5003a2c7400d82c51b75006e58e8dc51b76006c330859a80370b8400d401d8c1a18446e6846b1b61) (ReplayFast.packedGroup 6 0x8449480ff0692005c1c691d51356006c4d180150a6e14d41e883cd04ba00644af899705ca03cc10c8ef71e1645a406489a90062008c95d85f4802b00140bb93b500221364242802b0692141c1b9838d00420f9c29a8e3d0036005411490ed00c500861f3899c800b0f9c4ce801100d6001200dc01107ce05dc1c681ad001100164d1801b005e1eac008817707ce001408b802105e609741b885370a6a26a4494895f093a01241a58b890c9a1c4c1cf880905b60acc40e882f065e4cf40ff893c805f05dc00280f71346006c433892880430014010801102ee0f9c08b8371180a268c00d83d104ba00bc3d589a900920d2c1cf82bd225a006401c87451a9900be7ac83e702ee06d47178f6709fa11b47a64005934605dc1e883cd10a20e3475b80050d9a1b5475e8e351d71009e07f8866802f01ac008401580220dc41f381770a6e2e34a0a8259068a0bc460284e3216900460008011003600541f3899d004e005c00ed43912d9004600d801507ce267400880270f2223ec407809b1711004600a801b00220f9c0bb838d0e7e007403082d501ee1eb412f82d106f20e4c385818909b9007600e80f70036005401080270136500a013c38d031100861c691d4803b0f9c4ce873f003a00440bb838d0042009c05d83930e16008c2708e56804f4a4c39e402382ee0e3405d83930e163852010c01500220f9c4ce80ff01363aca00ec177017208b400e801107ce05dc0da82d5000200741f38177036a029c00d8015002226741c6801719e2203c47d802100460cc42d096151dbd008e00a801b06de0f9c3d98a810d321e52010c3e7071a31f497786990b4100761f3838d00221d740bb81b5017200748d182450c1e0de4a2785992a3e227c0d38d62803b05dc11680b880370e344d540118036004416d83e7133a005407f804e803700041e883cd003609441c6810302ee418c05f82691eb1006e1e892b105f5005e0bb8268802b05dc494401187ce03b40de400d8aa20eba005c36b1125002605281170eba01ac90c800d001208fc1b993b5069202c4054953480130024002808700163be4007c32d0379003605d81be80171b4c36686d519ce3c2415b8f0080130e7476f8035025e18ec6a38ef90a2211bc77780c7082201140ea400180d60002003c96d01fa24a2000c0190022000401085d101ee002c00482db009d0006006800700160bec17c825900420de40078015005e09a41c3832b0a5e0b84120801d00020a0c7b592070452564c37e4001800e00bc007838704d2003400a8021030a02740bf9465097a0002008c00b05f60be412c802106f2005401785330a6a14dc0bb908504d200442d9801b07ce00840178017003b08bc01d401b802a0084a32822d013900460bb800b05f6008417c83790a6e00540089465044e00f401b4011804206140038015001e002c17c837905f6096400685370a6a4214004817704d200bc071801101461b7c114822f1ed6006c20880ea803700340078015004206141ee401187ce00bc37e801b033a017a006c021000e002c17c82fb001e0054004802f0ece116424682dd137e009c1a886ad0366028c2ee8483044e10dc0bb82690036216404e400b81f200840c2803302fe0074032800d001e001c008817701da00841bf8141002a1d9c22c838705ba16f44df86690b921ab4011814b1ac6109c472800b0a85008e0179221045a008a019c01d00ca00840038015001e090401781531b0a30fc04f83e2803b0084007800d0482002400e81851b2e05fc4df80a3043e33fa00ec021002a003c008802f003a077c37e401d80420054120802f2ae21b7c00e8fbb0a9211ac42c8f791fb6071c7d5401d804200bc1168023003a4882006c00f000e00440bb80ed0e7a10dc0064011801209a400c80110e7a000c4ad8e7880230024003800f005e00641c38269004206140198117036a30148a6801100361aa435683c9007205fc0cd4039a8b20372019c007070e09a407c8042801f001c1c38039001e00cc13483c3002a00840c2802f007e010400883e3003201340d881b300aa4a4c2cc90d300ae2d8489191c080af0ca4891829880ab0104010804d036200bc01c80150066003c00883e306f209a408a821123810136019800f0082006401f825900420de41e18009030a468c1688c05229a1664869956c808300cc037403f801e00241e18019022500e6007803304d200bca32801d00720044373801a807300cca2c801d01ba267400781f302b5003e0108241000e0024019800f070e09a400a8021005e0f4401c86f10dce00ec04e8c3f02a900ee1169221003500e60048007005e525420883d4801f003c16d8009006609a41e187a9131e24f40448913060e174a01bcf6b013900ce0038009004205dc2e880ed01ee015a00ec387000d00560038407005e0054134801d0dca006a00ec007002a471c0048387003218ac01081852a3e45a40da80ef0a8e1bdc00e82dd02fd006e5b5869f0bf238aa00ac6f7002a00bc0bb832b05c2001c21b840f238e03b4010837f028218b43158a770012090411380a300760be417d83e51ed600dc15040158c020082006c021030a0bec39c82d2800f01d40178019037a0f9c003800d04d20eec08580bd2239003600381bd07ce006403a8021005e0dfc0bd939300ba0be40f98523223a0b8402a832a800f))) (q (ReplayFast.packedGroup 6 0x3c009c99d00230004003800b001a1e244d180471352265c058821912bd003e000800d00160044003813b0f12263c0568047132e0d24058912907461ce4acf84de801b26ac00980070016003c006843b085a26a44898929132e07c44b64013800e263c005842d001e10d40068421087614241a9875504ba26742bc959f12b61ce40018bd1179e3a0c0258053144d003e1e380ed00fa1262006c0050002003443688630016169426684b502820d4c87785090c2a10ec21683770ed2001c4c789a313520eac0429061068e08fc0f080e7242e525ca79832f0582085413b8760801b0004002800b06a643bc00384b5014e133434a8509131e268c676857909f22672005c97b0002002c4cb801312be003ca61864d001a26ac1b183850312001c4c780b51345004e000800d13560e140c4800b132e004c4b69175003d004e0008013001a26ac1b183850312003c003898f06f6140c12989128027000400689ab13460e144948013122603e40c1401380020e1400681891356002c4cb800f0b56061c4af817d104200744ce400d8016265c007840b12be004c494800d06ae142c28d8953035e25b2006c00d00270004007800b132e102c1c48007131e268c00b927f127a244c32d82e9031a0c1a005c0130016096c4d5800113461ecc8af8bbf11f9004e0058015001b003c12d800d00260d542854015801e0d5c285825b00270004003898f1346062c494400b800a12e4007876708b2001c0a0800b0712136a006c001000e263c4d18913097e24f2005c00b133a0034000800f070a0d5c4d581890abe520c4b6400d8002004a005d393070a002c01489130002268c8b387fb0ffa41b4420915f0019003e00089a913461ee4003898f074a23bc3f6800f04b640da007c015132e00044d18007131e26a41d288ef0fda1ee4007818d206d003e00790db1225003e4af80011346001c4c789a9074a23b43f587b90cae0bac00c80211356003c4894021831a50c2007c8ef0fda080c00792770b4a24f41af81f712a60214057401980020bac4d18007131e0e9447787ed0f720cdc1b1838a802b0004003898f134600548b3880511de032a00ac913002a26ac0008007131e268c4d480f50749005600089a313521ee400a830506c224a41ca895f05d242c200ac001000e263c4d183370f720e9447787ed001e096c1c7400f84060e5449e82e91e4900361ad8970801700040164007800e014400582910016001c00c800d001e0e2412183b1173e49fc4cb893d05d2244c4af81eb02a20c144b690b90e9a1c4c2dc400f8032265c000800b001e0e1c0038025002726ac4d189130b7e457a007c001001a001c00589a300ce0dec28181ba801b0004006893d20c6002c04089a9122600644cb8bf50ffa210481b400d8002002c0408007135200bc00089a30cb20e14348946103e60ba447685870fd6216a003c00b1252061c0038387133a5714838883f206e0004494800b030e001c1c3899d06c203b44cb8c8f0e7e00343d480811726079c01140078002002c4948361030e003400387a901022e4c01183810b0a159c48982e9037a02b40f58996800f000413089290b02002c1b08187001a268c007893d291600840b68843133a001c4648f8b1e420e2434a907f1351003e0008261125216040058187001a268c1d889a9066e0fc413f895312da003c05681bc801f1da428689971f16229431d93ff12bd0036000800b070a268c0c4800f0026267405689ab1252265c8ea818726464bbc006910111ea1a4c3ea893d0ffa086c42d4013801600041c28189134626ac49480ff030e219a007c00100160e140c489a3070e267400789ab004e24a2007c25b0017002c4bd801308560b84007849880270054494848b135226ac0089393133a12d40a080190026265c3b58b5b12be01fc5094015800200144d189ab0d3200ac00a84a120c626a449e865906822c6c2a8802f8032265a00ac001134626ac34c802b26b623ec407836f02ce244c9da926710ce267407b8387006209842ca801500ea2c7431d8db28057001400089a313561a6400885af0942012449e89130032004c4cb90af0e5203644af92d1000612b2005c00b12f60b844d585090056133424c84f9001d00ae21d8913085a26a44b68929000e00ac2c0847301da265a015c00506a610ec48985090e7e10b44d4892906ce4ed487786950b020c0c239880d1016265c3f487e7005e007e056899c801b007c07b8866801700344bd8001000a268c015892912da001ca6288090ffa20bc43387a900222e4c2508049127a244c389828f1722257c005899680630e1c00f402b80020c3c489848b13520d0c4b680110f12019c4d180ad06ba265a008c0010056268a006c001134600344bd848b002200ae3d589a8802325b4008838701da2674a418996802312d426681410f1200448ee875d019e00540634011800200441b480a705c2268c015841f09e500ae000826110e100a60008188801b00a4015800c805f000413083cb094613a2015d063276900a600080050f12268c3d58189135212849da400da76a24a4002800d094225ea006c001127a1e244d1897b001202b44d491d5132e0d04006402380020592004c0cf001100860c380288037172c2ad401788b242aa00ac0010c6d004607082ac800b0044002817707ce4ed426c84850056) (q (ReplayFast.packedGroup 2 0x26a418780b10cae1554494895f067a475458d400380020014076800b001a001c004807b001e1274024834b08f619c434193910e7608fc0ff8c7901e2006c0f6839712b6000c5e5400f800a03b41c38012801300141c3899d001600343c4800909160042002c005000e002c007807d0ad9003e006878901a6) (ReplayFast.packedGroup 0 0x89a3000e263c00687890016000c3d4836b008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35714 : (runProg 6 (evenMask 217) (s35714,get4 s35714 0) p35714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h60 h72 h76 h80 h84 h88 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u12 := (R (R (R (R (R Z4748 u8 8) u60 60) u72 72) u76 76) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s35714 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z7731,(R u1 Z5 1)⟩,⟨Z1127,Z5234,Z1127,Z1127⟩,⟨(R u108 Z1849 108),(R Z6294 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2586 49),Z7022,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z5556 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u39 Z2031 39),Z6514,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2777,(R Z7197 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4753 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),Z5852,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z7386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z778 12),(R (R Z4864 u8 8) u72 72),(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u93 Z1594 93),(R Z6110 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6814,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3206,Z7518,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7767,(R u1 Z45 1)⟩,⟨(R Z1170 u24 24),(R (R Z5282 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6344 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2626,(R Z7072 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z3763,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1362,(R (R Z5651 u60 60) u124 124),Z1362,Z1362⟩,⟨(R (R Z2080 u72 72) u103 103),Z6568,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2804 39),Z7260,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4773 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5966,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z6753,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2969 u60 60),(R Z7415 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,⟨Z2459,Z6844,Z2459,Z2459⟩,⟨Z3259,Z7552,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7807,(R u1 Z92 1)⟩,⟨(R u88 Z1231 88),Z5439,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1953,Z6380,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z7094,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R (R Z5735 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2159 u44 44),Z6614,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2840,(R Z7306 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4812 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z6006,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6774,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,(R Z7452 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5112 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1760 u97 97),Z6204,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2506 113),Z6871,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3293,Z7618,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z5492,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z6428,Z1974,Z1974⟩,⟨Z2756,Z7158,Z2756,Z2756⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨(R u12 Z1416 12),(R (R Z5783 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,Z6674,Z2209,Z2209⟩,⟨Z2871,Z7352,Z2871,Z2871⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4836 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),(R Z6792 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3050 u124 124),(R Z7481 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u93 Z1077 93),Z5176,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z6936 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,Z7703,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7739,(R u65 Z20 65)⟩,⟨(R u88 Z1134 88),Z5254,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1853 108),(R Z6310 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2590 49),Z7047,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1347,Z5583,Z1347,Z1347⟩,⟨(R u39 Z2036 39),Z6524,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2781,Z7206,Z2781,Z2781⟩⟩,⟨⟨Z554,(R (R Z4757 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1475 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2279 108),Z6729,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2927 113),Z7393,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z784 12),(R (R Z4869 u8 8) u72 72),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R Z1627 u24 24),Z6120,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2412 109),Z6830,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z7523,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z7774,(R u65 Z65 65)⟩,⟨(R u88 Z1178 88),Z5296,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨(R Z2649 u60 60),(R Z7077 u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u39 Z315 39),Z3771,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1382,(R (R Z5677 u60 60) u124 124),Z1382,Z1382⟩,⟨(R Z2107 u33 33),Z6582,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2817,Z7271,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z576 12),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u93 Z1496 93),Z5974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6758,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2979,(R Z7436 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1733 u33 33),Z6166,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u108 Z2467 108),Z6850,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7817,(R u1 Z102 1)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z5451 u60 60) u124 124),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1960,Z6392,Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z7120,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5740 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u108 Z2166 108),Z6624,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2845,Z7319,Z2845,Z2845⟩⟩,⟨⟨Z682,(R (R Z4816 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1529 93),Z6014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3023 u60 60),(R Z7457 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5135 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1765,Z6216,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3300,Z7625,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3679,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1316,(R (R Z5500 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u39 Z1981 39),Z6440,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2762,Z7169,Z2762,Z2762⟩⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,⟨(R u20 Z1424 20),(R (R Z5787 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2215,Z6684,Z2215,Z2215⟩,⟨(R u88 Z2876 88),Z7361,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z729,(R (R Z4842 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1566 29),Z6064,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7488 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1095,Z5188,Z1095,Z1095⟩,⟨Z1824,Z6256,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R Z6945 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7744,(R u65 Z28 65)⟩,⟨Z1138,Z5258,Z1138,Z1138⟩,⟨(R u108 Z1859 108),(R Z6326 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2604 113),Z7060,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z3739,Z282,Z282⟩,⟨Z1353,Z5597,Z1353,Z1353⟩,⟨Z2047,Z6540,Z2047,Z2047⟩,⟨Z2785,Z7239,Z2785,Z2785⟩⟩,⟨⟨Z558,(R (R Z4764 u8 8) u72 72),Z558,Z558⟩,⟨(R u93 Z1484 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6734,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z2942,(R Z7398 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z793,(R (R Z4874 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1631 u24 24),Z6132,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2433 u103 103),Z6835,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3234,Z7535,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7784,(R u65 Z69 65)⟩,⟨(R u88 Z1182 88),(R (R Z5307 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1936,Z6364,Z1936,Z1936⟩,⟨(R (R Z2676 u84 84) u124 124),Z7082,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨Z1388,(R (R Z5705 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z6590,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,(R Z7294 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R Z4800 u8 8) u72 72),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R u29 Z1501 29),Z5986,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6763,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,(R Z7441 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z979,Z5066,Z979,Z979⟩,⟨(R Z1737 u33 33),Z6178,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u108 Z2478 108),Z6855,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3272,Z7583,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7842,(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5461 u60 60) u124 124),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,⟨Z2742,Z7126,Z2742,Z2742⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1408,(R (R Z5750 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u108 Z2175 108),Z6656,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2852,Z7331,Z2852,Z2852⟩⟩,⟨⟨Z692,(R (R Z4822 u8 8) u72 72),Z692,Z692⟩,⟨(R u93 Z1533 93),Z6022,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6783 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3042,(R Z7463 u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z5145 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1800,Z6223,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6883,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3310,Z7692,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3684,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1328,Z5508,Z1328,Z1328⟩,⟨(R u39 Z1987 39),Z6494,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,Z7180,Z2769,Z2769⟩⟩,⟨⟨(R Z508 u76 76),Z3880,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,(R (R Z5814 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u108 Z2220 108),Z6698,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u88 Z2881 88),Z7369,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z748,(R (R Z4848 u8 8) u72 72),Z748,Z748⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6803,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3169,Z7495,Z3169,Z3169⟩⟩,⟨⟨(R Z1116 u24 24),Z5209,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,Z6274,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6983,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,Z7718,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,Z7755,(R u1 Z37 1)⟩,⟨Z1160,Z5264,Z1160,Z1160⟩,⟨Z1863,(R Z6336 u80 80),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z7067,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3759,Z292,Z292⟩,⟨Z1357,Z5618,Z1357,Z1357⟩,⟨Z2070,Z6552,Z2070,Z2070⟩,⟨(R u39 Z2795 39),Z7245,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4769 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5958,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z6742,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,(R Z7405 u80 80),Z2964,Z2964⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4887 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u88 Z1643 88),Z6140,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2455,Z6839,Z2455,Z2455⟩,⟨Z3245,Z7542,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7796,Z88⟩,⟨Z1190,Z5419,Z1190,Z1190⟩,⟨Z1945,Z6368,Z1945,Z1945⟩,⟨(R (R Z2680 u84 84) u124 124),Z7087,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3811,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1392,Z5721,Z1392,Z1392⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R Z2836 u103 103),(R Z7301 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z4806 u8 8) u72 72),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2995 u124 124),(R Z7445 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5091,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1755,Z6192,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6861,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3279,Z7599,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5474,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1970,Z6416,Z1970,Z1970⟩,⟨Z2749,Z7146,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z472 12),Z3854,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1412,Z5759,Z1412,Z1412⟩,⟨Z2182,Z6664,Z2182,Z2182⟩,⟨(R Z2864 u24 24),Z7348,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z696,(R (R Z4827 u8 8) u72 72),Z696,Z696⟩,⟨Z1552,Z6030,Z1552,Z1552⟩,⟨(R u45 Z2339 45),(R Z6788 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3046 u124 124),(R Z7467 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),Z5163,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6231,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2528 49),Z6916,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3315 u124 124),Z7697,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R (R Z5529 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u39 Z1998 39),Z6502,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2773,(R Z7191 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z513 12),Z3884,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5848,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2225 108),Z6712,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u88 Z2885 88),Z7375,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4855 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z6088,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6809,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3183,Z7513,Z3183,Z3183⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5219 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z6284,Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z6991,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,Z7723,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7733,(R u1 Z12 1)⟩,⟨Z1131,Z5243,Z1131,Z1131⟩,⟨Z1850,(R Z6298 u80 80),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7023,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3719,Z244,Z244⟩,⟨Z1344,Z5557,Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z6516,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2778,(R Z7199 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z531,(R (R Z4754 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1472 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2269 108),Z6723,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2901 49),Z7387,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z780,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z780,Z780⟩,⟨(R u93 Z1595 93),Z6114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z6815,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,Z7519,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7770,(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),Z5283,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R Z6346 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R Z7073 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z3764,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,Z5656,Z1368,Z1368⟩,⟨(R (R Z2081 u72 72) u103 103),Z6572,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u39 Z2807 39),Z7263,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z4775 u8 8) u72 72),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1493 93),Z5968,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6754,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2970 u60 60),(R Z7417 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1723,Z6154,Z1723,Z1723⟩,⟨(R Z2460 u44 44),Z6846,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,Z7810,(R u1 Z99 1)⟩,⟨(R u88 Z1236 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨(R u113 Z2714 113),Z7101,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5736,Z1400,Z1400⟩,⟨(R Z2162 u44 44),Z6616,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2841,Z7311,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4813 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z6008,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6775,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3018,(R Z7453 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u20 Z991 20),Z5114,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1761 u97 97),Z6210,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3294,Z7619,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R u93 Z1299 93),Z5493,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨Z2757,Z7159,Z2757,Z2757⟩⟩,⟨⟨Z495,Z3873,Z495,Z495⟩,⟨(R u20 Z1418 20),Z5784,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2211 u44 44),Z6676,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2872,Z7353,Z2872,Z2872⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4837 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7482 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z5179,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R Z6938 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,Z7704,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7740,(R u65 Z21 65)⟩,⟨(R u88 Z1135 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,(R Z6314 u80 80),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z7053 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3735,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1348,(R (R Z5584 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u39 Z2038 39),Z6528,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2782,Z7207,Z2782,Z2782⟩⟩,⟨⟨Z555,(R (R Z4759 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1476 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6730,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u113 Z2928 113),Z7394,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z787,(R (R Z4871 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1628 u24 24),Z6126,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2420 109),Z6831,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3216,Z7531,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,Z7775,(R u65 Z66 65)⟩,⟨(R u88 Z1179 88),Z5297,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨Z2660,(R Z7078 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u39 Z320 39),Z3773,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,(R (R Z5690 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2110 109),Z6584,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2818,Z7278,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z4782 u8 8) u72 72),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u93 Z1497 93),Z5976,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6759,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2982,(R Z7438 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z936,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z936,Z936⟩,⟨(R Z1734 u33 33),Z6170,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2469,Z6851,Z2469,Z2469⟩,⟨Z3266,Z7579,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7833,(R u1 Z103 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5457,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,⟨Z2731,Z7122,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5741,Z1404,Z1404⟩,⟨Z2171,Z6626,Z2171,Z2171⟩,⟨Z2846,Z7323,Z2846,Z2846⟩⟩,⟨⟨Z685,(R (R Z4817 u8 8) u72 72),Z685,Z685⟩,⟨(R u93 Z1530 93),Z6016,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6779 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3025,(R Z7459 u80 80),Z3025,Z3025⟩⟩,⟨⟨(R u20 Z998 20),Z5141,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u39 Z1770 39),Z6218,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2515 113),Z6877,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3304,Z7688,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3680,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1321,(R (R Z5503 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u39 Z1983 39),Z6444,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2763,(R Z7173 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z505,Z3877,Z505,Z505⟩,⟨(R u12 Z1425 12),Z5800,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2217 108),Z6688,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2877,Z7362,Z2877,Z2877⟩⟩,⟨⟨Z745,(R (R Z4845 u8 8) u72 72),Z745,Z745⟩,⟨(R u29 Z1567 29),Z6068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6800,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1101,(R (R Z5190 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1825,Z6258,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z7709,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3495,Z7745,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z1860,(R Z6328 u80 80),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z7062,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨Z1354,Z5604,Z1354,Z1354⟩,⟨(R Z2056 u8 8),Z6546,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2786,Z7240,Z2786,Z2786⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6735,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,(R Z7400 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z796 12),(R (R Z4875 u8 8) u72 72),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R Z1632 u24 24),Z6134,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2435,Z6836,Z2435,Z2435⟩,⟨Z3235,Z7538,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7785,(R u65 Z70 65)⟩,⟨(R u88 Z1183 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1937,Z6365,Z1937,Z1937⟩,⟨(R Z2677 u84 84),Z7084,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),Z3795,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1389,(R (R Z5706 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z6592,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,(R Z7296 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z4801 u8 8) u72 72),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u29 Z1502 29),Z5988,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R Z6764 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,(R Z7442 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z980,Z5069,Z980,Z980⟩,⟨Z1749,Z6182,Z1749,Z1749⟩,⟨(R Z2485 u80 80),Z6857,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3273,Z7584,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7844,(R u65 Z117 65)⟩,⟨Z1254,Z5462,Z1254,Z1254⟩,⟨Z1967,Z6408,Z1967,Z1967⟩,⟨Z2743,Z7131,Z2743,Z2743⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1409,(R (R Z5751 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u108 Z2176 108),Z6658,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2854,Z7343,Z2854,Z2854⟩⟩,⟨⟨Z693,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z693,Z693⟩,⟨(R u93 Z1534 93),Z6024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z6784 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3043,(R Z7464 u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u20 Z1005 20),Z5146,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1801,Z6224,Z1801,Z1801⟩,⟨(R u49 Z2524 49),(R Z6886 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3311 u124 124),Z7694,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3688,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1329,Z5517,Z1329,Z1329⟩,⟨(R u39 Z1990 39),Z6496,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2770,Z7183,Z2770,Z2770⟩⟩,⟨⟨(R Z509 u76 76),Z3881,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5815 u60 60) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2222 108),Z6700,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u88 Z2882 88),Z7371,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z750,(R (R Z4850 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6804,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3179,Z7496,Z3179,Z3179⟩⟩,⟨⟨(R Z1117 u24 24),Z5211,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z6276,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6984,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3506,Z7756,(R u1 Z39 1)⟩,⟨Z1165,(R (R Z5265 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u108 Z1864 108),(R Z6338 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2615 113),(R Z7068 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z3760,Z293,Z293⟩,⟨Z1358,(R (R Z5622 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2073,Z6556,Z2073,Z2073⟩,⟨Z2796,Z7247,Z2796,Z2796⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4770 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5960,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6743,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R Z7409 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z926,(R (R Z4888 u8 8) u72 72),Z926,Z926⟩,⟨(R u88 Z1647 88),Z6146,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2456 u44 44),Z6840,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3246,Z7543,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7803,(R u1 Z89 1)⟩,⟨Z1193,(R (R Z5428 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1946,Z6370,Z1946,Z1946⟩,⟨Z2681,Z7089,Z2681,Z2681⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3813,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1393,(R (R Z5722 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2146,Z6608,Z2146,Z2146⟩,⟨(R Z2837 u103 103),(R Z7302 u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4809 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5996,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6770,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2996 u124 124),(R Z7447 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5099 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1756,Z6198,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6862,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3280,Z7606,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨Z2750,Z7148,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z475 12),Z3856,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1413,Z5760,Z1413,Z1413⟩,⟨Z2187,Z6668,Z2187,Z2187⟩,⟨Z2867,Z7349,Z2867,Z2867⟩⟩,⟨⟨Z714,(R (R Z4831 u8 8) u72 72),Z714,Z714⟩,⟨Z1553,Z6032,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z6789 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3047 u124 124),(R Z7474 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u29 Z1051 29),Z5164,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6232,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2529 49),Z6921,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3316 u124 124),Z7699,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨(R u39 Z1999 39),Z6504,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2774,(R Z7193 u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z516 12),Z3885,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5849,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2231,Z6714,Z2231,Z2231⟩,⟨(R u88 Z2886 88),Z7376,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z6100,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6810,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3195,Z7514,Z3195,Z3195⟩⟩,⟨⟨(R u88 Z1122 88),Z5226,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1846 108),Z6288,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),Z7003,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3451,Z7724,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3458,Z7735,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1132 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,(R Z6300 u80 80),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z7024,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨Z1345,(R (R Z5569 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u39 Z2033 39),Z6518,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2779,(R Z7200 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z550,(R (R Z4755 u8 8) u72 72),Z550,Z550⟩,⟨(R u29 Z1473 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2270 108),Z6725,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u49 Z2907 49),Z7390,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z781,(R (R Z4866 u8 8) u72 72),Z781,Z781⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6817,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,Z7521,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7771,(R u65 Z63 65)⟩,⟨(R u88 Z1175 88),Z5294,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),(R Z6348 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u20 Z2644 20),(R Z7074 u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z299 u72 72),Z3765,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,(R (R Z5660 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨Z2809,Z7266,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z571 12),(R (R Z4779 u8 8) u72 72),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 Z1494 93),(R Z5970 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6755,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2972 u60 60),(R Z7421 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4899 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1729,Z6156,Z1729,Z1729⟩,⟨(R Z2461 u44 44),Z6847,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3261,Z7554,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z7811,(R u1 Z100 1)⟩,⟨(R u88 Z1242 88),Z5442,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1956,Z6386,Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z7118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3826,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z5737,Z1401,Z1401⟩,⟨(R u108 Z2164 108),Z6620,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2842,Z7312,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4814 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6010,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6776,Z2329,Z2329⟩,⟨(R Z3020 u60 60),(R Z7455 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5124 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1762 u97 97),Z6212,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2508 113),Z6873,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,Z7620,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R Z1304 u81 81),Z5495,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1976,Z6432,Z1976,Z1976⟩,⟨Z2758,Z7161,Z2758,Z2758⟩⟩,⟨⟨Z502,Z3874,Z502,Z502⟩,⟨(R u12 Z1419 12),Z5785,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2212 u44 44),Z6680,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u88 Z2873 88),Z7354,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z722,(R (R Z4838 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1564 29),Z6058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6795,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7484 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z6250,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R Z6941 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3331,Z7706,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7742,(R u65 Z24 65)⟩,⟨(R u88 Z1136 88),Z5256,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1855 108),(R Z6316 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),Z7054,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3737,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1349,(R (R Z5585 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2042,Z6532,Z2042,Z2042⟩,⟨Z2783,Z7211,Z2783,Z2783⟩⟩,⟨⟨Z556,(R (R Z4761 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1477 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6732,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R u113 Z2933 113),Z7395,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z789 12),(R (R Z4872 u8 8) u72 72),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨Z1629,Z6128,Z1629,Z1629⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3232,Z7533,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,Z7782,(R u65 Z67 65)⟩,⟨(R u88 Z1180 88),Z5299,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1928,Z6360,Z1928,Z1928⟩,⟨Z2666,(R Z7080 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z321 u8 8),Z3774,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1384,(R (R Z5695 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2115 109),Z6586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z7281,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4783 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5978,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6761,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,(R Z7439 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4903 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1735 u33 33),Z6172,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u108 Z2472 108),Z6852,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3267,Z7580,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7835,(R u1 Z104 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5458,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1962,Z6398,Z1962,Z1962⟩,⟨Z2734,Z7124,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5744 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2172,Z6628,Z2172,Z2172⟩,⟨Z2848,Z7326,Z2848,Z2848⟩⟩,⟨⟨Z688,(R (R Z4819 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1531 93),Z6018,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z6780 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,(R Z7460 u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u20 Z999 20),Z5142,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1789 u33 33),Z6220,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6880,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3305,Z7689,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3682,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R (R Z5506 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u39 Z1984 39),Z6446,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2764,Z7177,Z2764,Z2764⟩⟩,⟨⟨(R Z506 u76 76),Z3878,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5811 u60 60) u124 124),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u108 Z2218 108),Z6692,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2878,Z7364,Z2878,Z2878⟩⟩,⟨⟨Z746,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z746,Z746⟩,⟨(R u29 Z1568 29),Z6070,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z6801,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7492,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1105,(R (R Z5191 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1828,Z6270,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6951,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z7710,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3498,Z7747,Z35⟩,⟨Z1146,Z5261,Z1146,Z1146⟩,⟨(R u108 Z1861 108),(R Z6330 u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2612 113),Z7064,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3756,Z290,Z290⟩,⟨Z1355,(R (R Z5605 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2067,Z6548,Z2067,Z2067⟩,⟨Z2787,Z7242,Z2787,Z2787⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4766 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z5954,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6737,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2952,(R Z7402 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4885 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u88 Z1637 88),Z6136,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2445,Z6837,Z2445,Z2445⟩,⟨Z3237,Z7540,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7786,(R u65 Z71 65)⟩,⟨(R u88 Z1184 88),(R (R Z5311 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1940,Z6366,Z1940,Z1940⟩,⟨(R (R Z2678 u84 84) u124 124),Z7085,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3799,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1390,Z5713,Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z6596,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2834 u103 103),(R Z7298 u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z4802 u8 8) u72 72),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1503 29),Z5990,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6766,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2993 u124 124),(R Z7443 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z981,(R (R Z5070 u60 60) u124 124),Z981,Z981⟩,⟨Z1750,Z6184,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6858,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3274,Z7585,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z7851,(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5463,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z6412,Z1968,Z1968⟩,⟨Z2744,Z7137,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z460 12),Z3850,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1410,Z5757,Z1410,Z1410⟩,⟨(R u108 Z2177 108),Z6660,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2857,Z7344,Z2857,Z2857⟩⟩,⟨⟨Z694,(R (R Z4824 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1535 93),Z6026,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R Z6785 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3044,(R Z7465 u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u20 Z1009 20),Z5147,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1811,Z6228,Z1811,Z1811⟩,⟨(R u49 Z2525 49),Z6887,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3312 u124 124),Z7695,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3690,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1330,(R (R Z5518 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u39 Z1993 39),Z6498,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2771,Z7186,Z2771,Z2771⟩⟩,⟨⟨(R Z511 u76 76),Z3882,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5816,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2223 108),Z6704,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2883,Z7372,Z2883,Z2883⟩⟩,⟨⟨Z767,(R (R Z4852 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1582 93),Z6084,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z6805,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3181,Z7498,Z3181,Z3181⟩⟩,⟨⟨(R Z1118 u24 24),Z5215,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,Z6278,Z1837,Z1837⟩,⟨Z2574,Z6987,Z2574,Z2574⟩,⟨Z3432,Z7720,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3528,Z7757,(R u1 Z42 1)⟩,⟨Z1167,Z5266,Z1167,Z1167⟩,⟨Z1867,(R Z6340 u80 80),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z7069 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3761,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,(R (R Z5647 u60 60) u124 124),Z1359,Z1359⟩,⟨(R (R Z2078 u72 72) u103 103),Z6560,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2797 39),Z7257,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4771 u8 8) u72 72),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6748,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2967 u60 60),(R Z7410 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z927,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z927,Z927⟩,⟨(R u88 Z1650 88),Z6148,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2457 u44 44),Z6842,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3254,Z7544,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7805,(R u1 Z90 1)⟩,⟨Z1200,Z5430,Z1200,Z1200⟩,⟨Z1948,Z6372,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7090,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3814,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1394,Z5732,Z1394,Z1394⟩,⟨Z2156,Z6610,Z2156,Z2156⟩,⟨(R Z2838 u103 103),(R Z7303 u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5998,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6771,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2998 u124 124),(R Z7448 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5106,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1757,Z6200,Z1757,Z1757⟩,⟨(R u49 Z2499 49),Z6869,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3284,Z7607,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6420,Z1972,Z1972⟩,⟨Z2754,Z7150,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1414,Z5775,Z1414,Z1414⟩,⟨Z2189,Z6670,Z2189,Z2189⟩,⟨Z2868,Z7350,Z2868,Z2868⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4834 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z6036,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6790 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3048 u124 124),(R Z7477 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z5174,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),(R Z6234 u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2530 49),Z6926,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,Z7700,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z6510,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2775,(R Z7194 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z518 12),Z3886,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,(R Z6716 u80 80),Z2233,Z2233⟩,⟨Z2887,Z7383,Z2887,Z2887⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4857 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),Z6102,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3202,Z7516,Z3202,Z3202⟩⟩,⟨⟨(R u88 Z1124 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,Z6290,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z7011,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,Z7725,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7736,(R u65 Z19 65)⟩,⟨(R u88 Z1133 88),Z5247,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1852 108),(R Z6306 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2589 49),Z7025,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3724,Z256,Z256⟩,⟨Z1346,(R (R Z5581 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u39 Z2035 39),Z6520,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2780,(R Z7201 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z551,(R (R Z4756 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2273 108),Z6726,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u113 Z2921 113),Z7391,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z783 12),(R (R Z4867 u8 8) u72 72),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨Z1625,Z6118,Z1625,Z1625⟩,⟨(R u109 Z2411 109),Z6829,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,Z7522,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7772,(R u65 Z64 65)⟩,⟨(R u88 Z1177 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6350,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u20 Z2647 20),(R Z7076 u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1381,(R (R Z5669 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2084 45),Z6580,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2815,Z7267,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4780 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R Z5972 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6756,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,(R Z7422 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4900 u8 8) u72 72),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1730,Z6160,Z1730,Z1730⟩,⟨(R u108 Z2466 108),Z6848,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3263,Z7556,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z7813,(R u1 Z101 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5443,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1957,Z6388,Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z7119,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5739,Z1402,Z1402⟩,⟨(R u108 Z2165 108),Z6622,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨Z671,(R (R Z4815 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1528 93),Z6012,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6777,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3021 u60 60),(R Z7456 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u20 Z993 20),Z5127,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1763 u97 97),Z6214,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,Z7622,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3677,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1307,(R (R Z5496 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u39 Z1978 39),Z6436,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2760,Z7165,Z2760,Z2760⟩⟩,⟨⟨Z503,Z3875,Z503,Z503⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5786 u60 60) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2214 u44 44),Z6682,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u88 Z2875 88),Z7357,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z724,(R (R Z4840 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6797,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7485 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z5187 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z6944 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z7707,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7743,(R u65 Z25 65)⟩,⟨(R u88 Z1137 88),Z5257,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1858 108),(R Z6318 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2603 113),Z7057,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z3738,Z281,Z281⟩,⟨Z1350,(R (R Z5595 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2044,Z6536,Z2044,Z2044⟩,⟨Z2784,Z7238,Z2784,Z2784⟩⟩,⟨⟨Z557,(R (R Z4763 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1483 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6733 u80 80),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R u113 Z2934 113),Z7396,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z790 12),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R Z1630 u24 24),Z6130,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u109 Z2424 109),Z6834,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3233,Z7534,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7783,(R u65 Z68 65)⟩,⟨(R u88 Z1181 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨(R Z2675 u124 124),(R Z7081 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨Z1385,(R (R Z5702 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2116 109),Z6588,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,Z7285,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z582 12),(R (R Z4799 u8 8) u72 72),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1499 93),Z5980,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6762,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,(R Z7440 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z962 u17 17),Z5062,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1736 u33 33),(R Z6174 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u108 Z2473 108),Z6854,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3268,Z7582,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7838,(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5460,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1963,Z6400,Z1963,Z1963⟩,⟨Z2737,Z7125,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5747 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u108 Z2173 108),Z6654,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2851,Z7330,Z2851,Z2851⟩⟩,⟨⟨Z689,(R (R Z4820 u8 8) u72 72),Z689,Z689⟩,⟨(R u93 Z1532 93),Z6020,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R Z6782 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,(R Z7462 u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u20 Z1003 20),Z5144,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1799,Z6221,Z1799,Z1799⟩,⟨Z2522,Z6881,Z2522,Z2522⟩,⟨Z3306,Z7691,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3683,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,(R (R Z5507 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u39 Z1986 39),Z6448,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2768,Z7179,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u76 76),Z3879,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5812,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u108 Z2219 108),Z6696,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u88 Z2879 88),Z7368,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z747,(R (R Z4847 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1569 29),Z6072,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6802,Z2382,Z2382⟩,⟨Z3158,Z7493,Z3158,Z3158⟩⟩,⟨⟨Z1114,Z5208,Z1114,Z1114⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6982,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,Z7711,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,Z7754,(R u1 Z36 1)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨(R u108 Z1862 108),(R Z6334 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2613 113),Z7066,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,⟨Z1356,Z5615,Z1356,Z1356⟩,⟨Z2068,Z6550,Z2068,Z2068⟩,⟨Z2791,Z7243,Z2791,Z2791⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4767 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z5956,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2953,(R Z7403 u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u20 Z896 20),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u88 Z1641 88),Z6138,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2449,Z6838,Z2449,Z2449⟩,⟨Z3242,Z7541,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,Z3589,Z7789,Z87⟩,⟨Z1186,Z5418,Z1186,Z1186⟩,⟨Z1943,Z6367,Z1943,Z1943⟩,⟨(R (R Z2679 u84 84) u124 124),Z7086,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1391,(R (R Z5714 u60 60) u124 124),Z1391,Z1391⟩,⟨(R Z2133 u97 97),Z6600,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2835,(R Z7299 u80 80),Z2835,Z2835⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z4804 u8 8) u72 72),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R u29 Z1504 29),Z5992,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2994 u124 124),(R Z7444 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z982,Z5071,Z982,Z982⟩,⟨Z1751,Z6190,Z1751,Z1751⟩,⟨(R u49 Z2491 49),Z6859,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3278,Z7587,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1278 u17 17),Z5472,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,⟨Z2748,Z7141,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z471 12),Z3852,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1411,(R (R Z5758 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u108 Z2178 108),Z6662,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2861,Z7345,Z2861,Z2861⟩⟩,⟨⟨Z695,(R (R Z4825 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1536 93),Z6028,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R Z6787 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3045,(R Z7466 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z1042,(R (R Z5162 u60 60) u124 124),Z1042,Z1042⟩,⟨(R (R Z1812 u97 97) u103 103),Z6229,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2527 49),Z6895,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3313 u124 124),Z7696,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3691,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z6500,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2772,Z7187,Z2772,Z2772⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5847 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2224 108),Z6708,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u88 Z2884 88),Z7373,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4854 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),Z6086,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6807,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3182,Z7500,Z3182,Z3182⟩⟩,⟨⟨(R Z1119 u24 24),Z5216,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1844 u44 44),Z6280,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2575,Z6990,Z2575,Z2575⟩,⟨Z3433,Z7722,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3531,Z7758,(R u1 Z44 1)⟩,⟨(R Z1169 u24 24),(R (R Z5274 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,(R Z6342 u80 80),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z7071 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3762,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1360,(R (R Z5650 u60 60) u124 124),Z1360,Z1360⟩,⟨(R (R Z2079 u72 72) u103 103),Z6564,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2801 39),Z7259,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4772 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5964,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),(R Z6749 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2968 u60 60),(R Z7412 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z928,(R (R Z4894 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1655 u80 80),Z6150,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2458 u44 44),Z6843,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3258,Z7545,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7806,(R u1 Z91 1)⟩,⟨(R u88 Z1229 88),Z5432,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,Z6378,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z7091,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1395,Z5734,Z1395,Z1395⟩,⟨(R Z2158 u44 44),Z6612,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2839 u103 103),(R Z7305 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4811 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6000,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R Z7451 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5111,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z6202,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6870,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3292,Z7611,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z6426,Z1973,Z1973⟩,⟨Z2755,Z7151,Z2755,Z2755⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨(R u20 Z1415 20),(R (R Z5780 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2203,Z6672,Z2203,Z2203⟩,⟨(R u88 Z2870 88),Z7351,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R Z6042 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6791 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3049 u124 124),(R Z7478 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6238,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2532 49),Z6931,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5539 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,⟨Z2776,(R Z7196 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4751 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨Z2893,Z7384,Z2893,Z2893⟩⟩,⟨⟨Z776,(R (R Z4858 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1593 93),Z6106,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6813,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3205,Z7517,Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1125 88),Z5233,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1848,Z6292,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z7015,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z7727,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35714 ok35714)
