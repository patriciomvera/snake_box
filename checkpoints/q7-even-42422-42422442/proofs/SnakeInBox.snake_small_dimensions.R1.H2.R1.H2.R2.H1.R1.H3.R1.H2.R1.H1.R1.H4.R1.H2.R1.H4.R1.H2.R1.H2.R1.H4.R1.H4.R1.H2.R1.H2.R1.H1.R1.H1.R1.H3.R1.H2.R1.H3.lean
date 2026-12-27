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
private def s37154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 9445795923012080205892) (lf 57349)) (node (lf 11745419399) (lf 7084261376612771282968) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910847266820) (lf 1130531059751780372) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443613413) (lf 7305649321597894688782) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 3391821) (lf 13490004101) (lf 13490004101)) (node (lf 11745452175) (lf 7822284264148849655836) (lf 11745452175) (lf 11745452175)) (node (lf 42336231399437) (lf 1130533259983028262) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 8560181044298291658772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9371810775139363586092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1153056753127964699) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 9445831926520331796502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 105564793733166) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 131956428636256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 9002947931467330224136) (lf 1810525) (lf 1810525)) (node (lf 140204310388959) (lf 9002902910864219226148) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 9445804931310846591046) (lf 2483134469)) (node (lf 1908901) (lf 9371729699350954491928) (lf 1908901) (lf 1908901)) (node (lf 13423403142) (lf 1130511268676403222) (lf 13423403142) (lf 13423403142)) (node (lf 15638257863) (lf 8781587005880947834894) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3490135) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581229) (lf 139648446742556) (lf 1581229) (lf 1581229)) (node (lf 130305886871693) (lf 1130517868833275972) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 882787994900365334) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 9371810776238875213870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 675614713043927048) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513849524) (lf 1153022668266995744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 121506572181645) (lf 139650057355316) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 7231790286609372577804) (lf 16980353237) (lf 16980353237)) (node (lf 70926084087873) (lf 8707800042780114944038) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1105927) (lf 3457327) (lf 9445840965605423759440) (lf 1105927)) (node (lf 24741897609229) (lf 9298077831044803428376) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 108862053597216) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 8559964871516177481748) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154239499) (lf 3195235) (lf 3154239499) (lf 3154239499)) (node (lf 29140480991253) (lf 100066161770526) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747527) (lf 1130531063778312272) (lf 7449747527) (lf 7449747527)) (node (lf 62129722695761) (lf 9445471638550141501462) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985504407) (lf 116558702215196) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 139650057355316) (lf 12416639129) (lf 12416639129)) (node (lf 188024407769110) (lf 1098953083653980168) (lf 188024407769110) (lf 188024407769110)) (node (lf 139654554501302) (lf 1062963868517138464) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 999886538786652302) (lf 138551351017536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 1130494775330652172) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 7674584201973245181964) (lf 17248821471) (lf 17248821471)) (node (lf 1157564758318907584) (lf 8560226100085774745656) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 9297870667660967264284) (lf 11611185293) (lf 11611185293)) (node (lf 15638077641) (lf 1130504672546062372) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930605) (lf 7305649324896429572116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9372026940224896368670) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 1130534364192292972) (lf 7584096337) (lf 7584096337)) (node (lf 17248952557) (lf 8560181045397803286550) (lf 17248952557) (lf 17248952557))) (node (node (lf 18143619751945) (lf 1294366) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558540946620442) (lf 9298113881832055013440) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12765696388744587329562) (lf 7305793433487435923464) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 114852565098911132447113276) (lf 7305658340891777351716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 1130517865209397262) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 133056612319460) (lf 6051207674188580175886) (lf 133056612319460) (lf 133056612319460)) (node (lf 3227913) (lf 8707755023276515573828) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 8560226107782356140102) (lf 1138821)) (node (lf 100617059360903) (lf 9297870665461944008728) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1130534358286712852) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 9002749776382260445198) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 16040452263) (lf 9371810766343270563868) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 1153059504457252902) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 8560226080294565445652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 9298113870836938735660) (lf 105015777091735) (lf 105015777091735)) (node (lf 133055135768722) (lf 8707502788712033533960) (lf 133055135768722) (lf 133055135768722)) (node (lf 68727329169461) (lf 1044925280483049504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 131953073193006) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 139654083887216) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 9003056017858387312648) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 8707800041680603316260) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 8707908152260916215888) (lf 4630814725)) (node (lf 1908873) (lf 7084369463003828371480) (lf 1908873) (lf 1908873)) (node (lf 1646665) (lf 1062934734277804054) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9445777878926756741134) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 131954281660588) (lf 7822194193255813709854) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306155323533) (lf 1130534361507938372) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372026984762366017710) (lf 1062931982679539734) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309060) (lf 131951596797976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 138550143057966) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416773) (lf 7305586267904576503816) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 1062957271447273504) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 116560447045686) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091053) (lf 1130512367248523272) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 675616912067182604) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 9076897053841562697766) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 9445804950002544263272) (lf 4764803079)) (node (lf 59926403915789) (lf 8855446045267516456984) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 127553751547936) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 9076473705580984451092) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3228009) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 1130537660848177232) (lf 5033746447) (lf 5033746447)) (node (lf 132507192107241) (lf 7305739397988488773654) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 711652314142883974) (lf 138548935098396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 109963377180726) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 9076536749378697986056) (lf 14295834777) (lf 14295834777)) (node (lf 1040507) (lf 1153035862406725664) (lf 1040507) (lf 1040507))) (node (node (lf 18144022470681) (lf 1638472) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 1130512367516958732) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 8707691942095406694412) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 9076734934150581715000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 94568469331996) (lf 15906218125) (lf 15906218125)) (node (lf 1663051) (lf 1130517866685792292) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 7231952420594004721684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 1108015261108060268) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 8707800033984021921814) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330428900450345598996) (lf 98967589650476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548443) (lf 131954281152576) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 9002893888271801679880) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 7231952429390097743908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348927599370608644) (lf 139654083887216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664571351072) (lf 1071934784895041550) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7047258181) (lf 738668406630514702) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 9076734941847163109446) (lf 1204363)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276964864197) (lf 1130538756333289492) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986815079) (lf 8707745986390446866446) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 9298077833243826683932) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 1130531062167699512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856929839) (lf 9445669795834234535956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190661) (lf 3244417) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 8855247898978539700270) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 6789068426640514777096) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 1107976775717404704) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143888187405) (lf 100067638165556) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107765) (lf 1130480481410842632) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9076861008551869251592) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841377) (lf 9445669804630327558180) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 8781713142954398154832) (lf 13221568645)) (node (lf 3154485291) (lf 9297978751853001097240) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130538756467507222) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 9076870019049658892302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 8855220868584682405918) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1130531063107223622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 1153003976569126934) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691192343) (lf 86871887822876) (lf 3691192343) (lf 3691192343)) (node (lf 1405154423445291032) (lf 9297978767246163886132) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470204565) (lf 9445408580458776805384) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 1153029265336860704) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551681742394114621454) (lf 138550679928886) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 891789696731185164) (lf 1843297) (lf 1843297)) (node (lf 141304224686305) (lf 8560172056890246201400) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617434119) (lf 3178809) (lf 9445840980998586548332) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 9372026936926361485336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512009) (lf 138005084799008) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 891794094777696276) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3244397) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 112160789856286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1504262754050588686) (lf 1153059507275825232) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 141303419363561) (lf 9445561710542689075222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 819742003734659206) (lf 98966650126366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499755) (lf 139650191573046) (lf 499755) (lf 499755)) (node (lf 15034122392) (lf 9445480638052814864392) (lf 15034122392) (lf 15034122392)) (node (lf 2056435) (lf 1153049056546455584) (lf 2056435) (lf 2056435))) (node (node (lf 53328528793625) (lf 131955086458956) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325175) (lf 1130533258238197772) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 8781587004781436207116) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 9003074058645175894072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 3178821) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 1130538757407031332) (lf 876619) (lf 876619)) (node (lf 139104396091621) (lf 9445561709443177447444) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353741) (lf 1153059509154873452) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 8707908120375079010326) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893321) (lf 112161729380396) (lf 10268893321) (lf 10268893321)) (node (lf 1564827) (lf 112163608428616) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 8560181037701221892104) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 9076626836764408348708) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 5829873772398985314328) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 698140415546802196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1044913185855111182) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 9076734940747651481668) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 9076843028238220197958) (lf 1409359877)) (node (lf 15637880999) (lf 9371720692151699734552) (lf 15637880999) (lf 15637880999)) (node (lf 1026937276964839556) (lf 1153059503249293332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 8781541969884674048014) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 16174669997) (lf 123155772080156) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323595) (lf 1130537659237564472) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 9076861015148939018260) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670533) (lf 95667712540696) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 8855256906177794457646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916741) (lf 8559955857719852957704) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 936849882931986464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 116560312827956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559221) (lf 698140414741495816) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 9445831918823750402056) (lf 15101305037) (lf 15101305037)) (node (lf 70927023611969) (lf 7674728331454972461094) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 9003083079038570184784) (lf 11074183301)) (node (lf 11745452171) (lf 9298023787849274884120) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 137999849668640) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 6789077440436839301140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707914) (lf 3490145) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1089971177462849682) (lf 8855247890182446678046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854107422429315212) (lf 1130537660177088582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202601) (lf 7305649325995941199894) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 7986536471) (lf 936823494652723208) (lf 7986536471) (lf 7986536471)) (node (lf 139654554599654) (lf 1098987168514752544) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 105014031999119) (lf 116561118134336) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (node (lf 1585337444088905760) (lf 1098955282677235724) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 1157564759124345056) (lf 7674737348549831868472) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 7084261378811794538524) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 138005219033120) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1098959680723746836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 9298113863140357341214) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1130537662458789992) (lf 6510223437) (lf 6510223437)) (node (lf 16175194321) (lf 8707745990788493377558) (lf 16175194321) (lf 16175194321))) (node (node (lf 31337759301653) (lf 112160789856286) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 9298077853035035983936) (lf 516139) (lf 516139)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (node (lf 114852675792889672658419804) (lf 1153052355081388064) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293661) (lf 131955623329876) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588483047582) (lf 738668406630473742) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 9445831945212029468728) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989885655097348) (lf 3342661) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11142112669538808283150) (lf 7527091322972686172188) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 1130512369261789222) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8781532965983954173972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 9371765739143089799212) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430988) (lf 1153059509289091182) (lf 131956429430988) (lf 131956429430988)) (node (lf 16443662515) (lf 9445795897723312766998) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393353) (lf 138550008840236) (lf 12416393353) (lf 12416393353)) (node (lf 2056371) (lf 131955086458956) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 9445624753240890982408) (lf 1728667) (lf 1728667)) (node (lf 14093889002893577404478) (lf 9445615761434799013924) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1324114369164197927) (lf 8855139800492854706200) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 46734412128261) (lf 1130494775867523092) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1152999578522615822) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 9445777908613570691140) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 9445804930211334963268) (lf 155659)) (node (lf 15503581351) (lf 7526983234382605828120) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565911115702276) (lf 1062934734143586324) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676933) (lf 7674584203072756809742) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 3457357) (lf 13490135177) (lf 13490135177)) (node (lf 16040452267) (lf 8855301932278463594524) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 8707754996888236507156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 109962706092076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 1153059509825962102) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 9445840933719586553878) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 109962840309806) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9076734907762302648328) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 9076689887159191650340) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 9076897071433748742214) (lf 4630618117)) (node (lf 15637717129) (lf 6715425574329711493144) (lf 15637717129) (lf 15637717129)) (node (lf 126457260597382) (lf 1130512368188047382) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257831) (lf 9445669792535699652622) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3539287) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1974445) (lf 6641602572536254922782) (lf 1974445) (lf 1974445)) (node (lf 121510062301381) (lf 1130531062973005892) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 891795194289324054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309074) (lf 112160387203096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 112161863598126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 6124994647185017716744) (lf 14832804037) (lf 14832804037)) (node (lf 1103514964915290292) (lf 891820483057057824) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 1130494775062216712) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 7674512144379207122956) (lf 14832803997) (lf 14832803997)) (node (lf 14167680482238421401664) (lf 9445669805729839185958) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 8781713156148537688168) (lf 1006706695)) (node (lf 59926403964965) (lf 9371864807339775852568) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512069) (lf 138001997414432) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 8707538824106122330132) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154239495) (lf 3309923) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436399631) (lf 1062963871671484496) (lf 5436399631) (lf 5436399631)) (node (lf 70926084153425) (lf 7305658333195195957270) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615582834823) (lf 123155772080156) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 7379562420672666271798) (lf 12953526453) (lf 12953526453)) (node (lf 1540295949250248726) (lf 1107960283042938888) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 1144050111280365750) (lf 1071971067906097184) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999903581552459926) (lf 139650862661696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 1130504670935449612) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 8560027917512914272268) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157563658807279808) (lf 8707800052675719594040) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 9371657643955939688476) (lf 15906218149) (lf 15906218149)) (node (lf 14027399305) (lf 936838887815544859) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 7674584206371291693076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 138549069316126) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395977) (lf 1099008061853302892) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177937) (lf 9076689879462610255894) (lf 16175177937) (lf 16175177937))) (node (node (lf 31338296188949) (lf 138549069316126) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564861) (lf 9371900858127027437632) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 7674593222366639472676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1315079681447600132) (lf 138553498501216) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 96718788228421268288241696) (lf 1130531059349127182) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 6789077437138304417806) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 9002902928456405270596) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 8707800060372300988486) (lf 1204357)) (node (lf 127005875364007) (lf 6420241640352802766872) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 1098959680723705876) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 9076536752677232869390) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 12819226767) (lf 109961632350236) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 1130511270958104632) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 8707800032884510294036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 9371900847131911159852) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 9445372551661757775880) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 1107975676205760544) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1269907) (lf 1425454) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 139654889193596) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9076842994153359736840) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 8781587017975575740452) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9003056057440805912656) (lf 9463472261)) (node (lf 15637880969) (lf 7379517368183718068248) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 1130533258909286422) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3473755) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1130538759554515012) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 1071939182068498454) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 139649654702126) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295802005) (lf 8559964864919107715080) (lf 14295802005) (lf 14295802005)) (node (lf 7986896951) (lf 1071964470836232224) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414155484147122316) (lf 123157516910646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 1130517864806744072) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 9445408582657800060940) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904033) (lf 9445840942515679576102) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 9445840978799563292776) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 123155503644696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 138004279394336) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 9445408587055846572052) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3260777) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 9371810767442782191646) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 1130538760359821392) (lf 7449665551) (lf 7449665551)) (node (lf 141303419363565) (lf 8560117995003019984918) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 819742003801809042) (lf 139648446742556) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 864792845495992472) (lf 116560447045686) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101141145) (lf 9445471630853560107016) (lf 15101141145) (lf 15101141145)) (node (lf 1007731) (lf 1062977062656868384) (lf 1007731) (lf 1007731))) (node (node (lf 35736342749213) (lf 138551887888456) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 1130517865075179532) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 8707754992490189996044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 9445669815625443835960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 9297933718055750565916) (lf 130304812884133) (lf 130304812884133)) (node (lf 630859) (lf 1130531060825522212) (lf 630859) (lf 630859)) (node (lf 132507057873101) (lf 7305739396888977145876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 3277175) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 9297942734051098345516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 1108015258960576620) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17248952529) (lf 8781587010278994346006) (lf 17248952529) (lf 17248952529))) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 9372026958916594040896) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 9076680864566774104072) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 7305739405685070168100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12148121765) (lf 2064508) (lf 12148121765) (lf 12148121765)) (node (lf 12953575609) (lf 1130534357884059662) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 882783596853854222) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 8707800059272789360708) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 80273610948740) (lf 3440927) (lf 9445669823322025230406) (lf 80273610948740)) (node (lf 1515687) (lf 8855211858086892765208) (lf 1515687) (lf 1515687)) (node (lf 954875284611965060) (lf 1153002877057458196) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274567) (lf 9445615749340171108366) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 8855392004271011168284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1062950677531951160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 8707908119275567382548) (lf 8523751535) (lf 8523751535))) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879364) (lf 7231790284410349322248) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 1153012772662198304) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537050976269) (lf 105565196386356) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 1130481580922486792) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 9445795890026731372552) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841345) (lf 8781695104366632828964) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 9003074071839315427408) (lf 10000375941)) (node (lf 11745468587) (lf 7527136356769936703512) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 1153006726825377814) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 9445804900524521013262) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3375457) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1062958374113345606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 94568469331996) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331224) (lf 9371765743541136310324) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002017000365523092) (lf 828737101985218568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390070) (lf 936857579513495584) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10551816850933027127318) (lf 139650191573046) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362592303) (lf 1130534357481406472) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 936825693675978764) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224686273) (lf 8707746009480191049784) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764917767) (lf 3211577) (lf 9445831974898843418734) (lf 4764917767)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 135247849324571) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 936830091722489876) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 3285391) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 9298077834343338311710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050555918) (lf 1062977065811017832) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 132507192074449) (lf 7305793441184017317910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 100066161770526) (lf 1253401) (lf 1253401)) (node (lf 499739) (lf 109964048269376) (lf 499739) (lf 499739)) (node (lf 14228717720) (lf 7231952413996934955016) (lf 14228717720) (lf 14228717720)) (node (lf 2056427) (lf 1099008059235991584) (lf 2056427) (lf 2056427))) (node (node (lf 53330676293663) (lf 1671244) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 1153006726154289164) (lf 12819226783) (lf 12819226783)) (node (lf 1594336947366314084) (lf 9445669791436188024844) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3195205) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 8855247889082935050268) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1153059504323035172) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 7305793440084505690132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 1130537662861443182) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395719213236274) (lf 9076843001849941131286) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12416393367) (lf 116559775957036) (lf 12416393367) (lf 12416393367)) (node (lf 2056383) (lf 138551887888456) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 8707754990291166740488) (lf 1826971) (lf 1826971)) (node (lf 70927023792239) (lf 7305793448880598712356) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1026919682631049348) (lf 6420169582758764707864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1071934784021987342) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 9445669822222513602628) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 2483101701) (lf 3244321) (lf 9445777909713082318918) (lf 2483101701)) (node (lf 15637733513) (lf 8855220865286147522584) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 85222217744406) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9002902898769591320590) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 3359063) (lf 24740957888517) (lf 24740957888517)) (node (lf 1581231) (lf 131951865233436) (lf 1581231) (lf 1581231)) (node (lf 114912724082829) (lf 1130538758749208632) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 9445840932620074926100) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 8707529810309797806088) (lf 16443416787) (lf 16443416787)) (node (lf 134705544077493) (lf 1044936275599491104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 131953475846196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 9445840926023005159432) (lf 16980386013) (lf 16980386013)) (node (lf 70926889525345) (lf 7674737338654227218470) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 9076870055333542608976) (lf 13221666949)) (node (lf 15772016811) (lf 8855337958876459368472) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 138001057775648) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 7231799298206673846292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1130538759688732742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 7674584207470803320854) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 131953475846196) (lf 101717107974297) (lf 101717107974297)) (node (lf 188024407867462) (lf 1044909887320227848) (lf 188024407867462) (lf 188024407867462)) (node (lf 1144050111280365750) (lf 1107994367903711264) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 122606218043535) (lf 123158187999296) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 1153059502443986952) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976316379168) (lf 1107962482066194444) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 1157564759124345024) (lf 8560181064089500958776) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 140747891277856) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1107966880112705556) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 1130538761970434152) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347177) (lf 9076680872263355498518) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 18143619768329) (lf 116558836432926) (lf 18143619768329) (lf 18143619768329)) (node (lf 516123) (lf 9371864829330008408128) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 8707691939896383438856) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658419772) (lf 1108019656671526944) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 1736788) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 738668412469018638) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8559955861018387841038) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 9445840952411284226104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 3375433) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594852390) (lf 100066027552796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921925) (lf 1130517866820010022) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 9076680871163843870740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 7822284272944942678060) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430984) (lf 1108019656671526939) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577880275) (lf 9076870023447705403414) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 131955623329876) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 8560226073697495678984) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529086) (lf 7674737337554715590692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1324114368627269638) (lf 85772107743256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565911115726917) (lf 1130504671472320532) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443580645) (lf 6125057700878335901710) (lf 16443580645) (lf 16443580645)) (node (lf 3162391) (lf 8781713136357328388164) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391773) (lf 9445831951809099235396) (lf 1161938600137375748)) (node (lf 12282290311) (lf 8855148807692109463576) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 1130533258775068692) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 8560027918612425900046) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 3359055) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226791) (lf 105563585773596) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 9076689878363098628116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 112161729380396) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 9076428662987640897544) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 891802890870751264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221195) (lf 112161863598126) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 139653010145376) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9445669789237164769288) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 9445624768634053771300) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 9445831952908610863174) (lf 2483200005)) (node (lf 1515657) (lf 7379508360984463310872) (lf 1515657) (lf 1515657)) (node (lf 126457260597382) (lf 1130517865746268182) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577847527) (lf 8707908115977032499214) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3359067) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174817453) (lf 7084324430306089467934) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323589) (lf 1062957274601717828) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 936831191234117654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 116558433779736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 6789077433839769534472) (lf 16443482325) (lf 16443482325)) (node (lf 9298262528114529304756) (lf 936856480001851424) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990878240020267148) (lf 109963377180726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 1130504670667014152) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8707529812508821061644) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 8707908129171172032550) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 9076861061328427384936) (lf 1543577607)) (node (lf 33538124849165) (lf 8855392002071987912728) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 114359611818016) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 8781325800401094754324) (lf 16175145161) (lf 16175145161))) (node (node (lf 3154370575) (lf 3178857) (lf 3154370575) (lf 3154370575)) (node (lf 33538930286629) (lf 8855301933377975222302) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747471) (lf 1130533262801600592) (lf 7449747471) (lf 7449747471)) (node (lf 13577380161132323242064) (lf 9445480645749396258838) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 7822284278442500816950) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101239497) (lf 1152996279987732488) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 1098992666072973344) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 112163608428616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 882790748511567884) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 7231952416195958210572) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 8781587028970692018232) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 12684992653) (lf 6715389547731715719196) (lf 12684992653) (lf 12684992653)) (node (lf 15638012041) (lf 936838892849070116) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 8560027921910960783380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 3309941) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 1130537662727225452) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314385) (lf 9445624760937472376854) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31337759285257) (lf 139648580960286) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 123158187999296) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 8560172030501967134728) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 8560036937906308562980) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1315106069726666756) (lf 1966192) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11806492703664705601568) (lf 1062934733740933134) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 8781325797102559870990) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 9076689904751377694788) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8781587036667273412678) (lf 1138823)) (node (lf 1035927981531652230) (lf 6715389545532692463640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377247941) (lf 1098959681194197012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8781478919489890746382) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 16040452239) (lf 7822338307344378200092) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 1130512370469748792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8781587009179482718228) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 5534689829625983565832) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798452) (lf 1153011673150554144) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269899) (lf 138550143057966) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 137997836312584) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9445777875628221857800) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 9002947946860493013028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9076843033735778336848) (lf 10000343173)) (node (lf 1044936279761125512) (lf 7527091320773662916632) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9445795893325266255886) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1153059506470518852) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374702) (lf 1098960780235374614) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650343447) (lf 138548666662936) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 8855256909476329340980) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443416725) (lf 8707538817509052563464) (lf 16443416725) (lf 16443416725)) (node (lf 8523800679) (lf 1098986069003108384) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 131953610063926) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 1130531058946473992) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321375) (lf 738667307118886924) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904001) (lf 7305793459875714990136) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617368583) (lf 3473717) (lf 9076870070726705397868) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 131951596797976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 129752774836256) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 828743699054985236) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588742) (lf 1153035862406725659) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 132507192107217) (lf 8707691947592964833302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819738705199775878) (lf 94568603549726) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516157) (lf 131953610063926) (lf 516157) (lf 516157)) (node (lf 15034122440) (lf 7305658325498614562824) (lf 15034122440) (lf 15034122440)) (node (lf 2072827) (lf 1099005860212703264) (lf 2072827) (lf 2072827))) (node (node (lf 53328528793629) (lf 116561923440716) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 9445624755439914237964) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 9076843020541638803512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8855220867485170778140) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 1062939682415673380) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 8560117993903508357140) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 1130538762238869612) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107210014928) (lf 9076734915458884042774) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 138551351017536) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 9445615746041636225032) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 7674674287159932289060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148056197) (lf 2080894) (lf 12148056197) (lf 12148056197)) (node (lf 17248559295) (lf 1130538755930636302) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 891790796242812942) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 8781587035567761784900) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1089541) (lf 3473695) (lf 8707908146763358076998) (lf 1089541)) (node (lf 1368201) (lf 94568200896536) (lf 1368201) (lf 1368201)) (node (lf 1026932878649892996) (lf 1153006726691160084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274535) (lf 7674737325460087685134) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 1433773) (lf 116558702215196) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114897932) (lf 1130533261190987832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 9076843000750429503508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 86871619387416) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 9297969756748374245422) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200348022960848916) (lf 7305577260705321746440) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461525) (lf 882806686598234144) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85835946946058649289785356) (lf 109963242962996) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 698139315229851656) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 9445804897225986129928) (lf 8389369885) (lf 8389369885)) (node (lf 70927023743073) (lf 9076861023945032040484) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 9076861048134287851600) (lf 11074117765)) (node (lf 11611234443) (lf 8855301930079440338968) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 1153059503383511062) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 9076897040647423164430) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918820095354028164) (lf 3408225) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 9371729702649489375262) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1130533262130511942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946281) (lf 6789140491931134230550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 95667980976156) (lf 3691175955) (lf 3691175955)) (node (lf 1405158271937314840) (lf 8855301945472603127860) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 7986634823) (lf 882780298318970888) (lf 7986634823) (lf 7986634823)) (node (lf 140204310421687) (lf 1044943972181000224) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850933027127310) (lf 109964048269376) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088905808) (lf 1044912086343483404) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224555201) (lf 9076680890955053170744) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 9445840982098098176110) (lf 4765048839)) (node (lf 11611234445) (lf 139648178307096) (lf 11611234445) (lf 11611234445)) (node (lf 14027399365) (lf 135250333057056) (lf 14027399365) (lf 14027399365)) (node (lf 16040943787) (lf 1044916484389994516) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 3375473) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973740197) (lf 8855392005370522796062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1130533264412213352) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 7674728322658879438870) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619768341) (lf 105563719991326) (lf 18143619768341) (lf 18143619768341)) (node (lf 1007677) (lf 8855355995265201438784) (lf 1007677) (lf 1007677)) (node (lf 15034024088) (lf 7305739390291907379208) (lf 15034024088) (lf 15034024088)) (node (lf 2072701) (lf 1108015258624950304) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 138552156323916) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 1153059502712422412) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 9003074034455920082956) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 9003083065844430651448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 98966515908636) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 1130504672680280102) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 7674728321559367811092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 1108016360619688046) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 9445777883324803252246) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876937) (lf 131952938975276) (lf 10268876937) (lf 10268876937)) (node (lf 1466539) (lf 116561923440716) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 9002902895471056437256) (lf 1728715) (lf 1728715)) (node (lf 14093889002893577470062) (lf 7674728330355460833316) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 1368103) (lf 7084252369413516525592) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 85222083526676) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1098956382188863502) (lf 7852564517) (lf 7852564517)) (node (lf 3522835) (lf 8707908145663846449220) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 4630585349) (lf 3277089) (lf 9076861042636729712710) (lf 4630585349)) (node (lf 1515685) (lf 95667712540696) (lf 1515685) (lf 1515685)) (node (lf 598087) (lf 1130494776001740822) (lf 598087) (lf 598087)) (node (lf 16040927463) (lf 9445624756539425865742) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 1974447) (lf 9298239962830412316700) (lf 1974447) (lf 1974447)) (node (lf 130305886871749) (lf 1153059505665212472) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 738672804677025814) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283269) (lf 100065759117336) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8855301942174068244526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916693) (lf 9076464691784659927048) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980628) (lf 1062950674377408544) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 1474612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 85221278220296) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 6051171644292049518604) (lf 15101304989) (lf 15101304989)) (node (lf 70926889525313) (lf 9076689888258703278118) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9445804936808404729936) (lf 13221798021)) (node (lf 1053937981860438154) (lf 8855355973274968883224) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874249) (lf 107762541953056) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800392) (lf 7305586274501646270484) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 7084369466302363254814) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436432455) (lf 1153030366660919366) (lf 5436432455) (lf 5436432455)) (node (lf 70926084202577) (lf 8560027923010472411158) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 100615582834835) (lf 109961632350236) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 9298239976024551850036) (lf 12953526455) (lf 12953526455)) (node (lf 188021991850006) (lf 1062924286098145288) (lf 188021991850006) (lf 188021991850006)) (node (lf 139654554599606) (lf 1153030364848504864) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 122608365592727) (lf 131954281152576) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341879) (lf 1130484879725854732) (lf 8523341879) (lf 8523341879)) (node (lf 1585337444088807456) (lf 1152998479010988044) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 1157564759124213952) (lf 9076689898154307928120) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 8855148809891132719132) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 140754333728800) (lf 13490495625) (lf 13490495625)) (node (lf 59930564993069) (lf 1153002877057499156) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5570207763) (lf 3424627) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 131951999451166) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1153059508886437992) (lf 6510223433) (lf 6510223433)) (node (lf 16175177961) (lf 9445615753738217619478) (lf 16175177961) (lf 16175177961))) (node (node (lf 31338296188951) (lf 123155906297886) (lf 31338296188951) (lf 31338296188951)) (node (lf 1007679) (lf 8855392024062220468288) (lf 1007679) (lf 1007679)) (node (lf 761883) (lf 9076626821371245559816) (lf 761883) (lf 761883)) (node (lf 114852675792889672658288700) (lf 1153055653616320544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625612834976808796184) (lf 138552693194836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862534689) (lf 1130494775464869902) (lf 70922862534689) (lf 70922862534689)) (node (lf 1990887) (lf 8781316789903305113614) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 7674737355146901635140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004103) (lf 3408201) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 9297978754052024352796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 1130531060959739942) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 9445615752638705991700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 8855301941074556616748) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1130538762775740532) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9445804904922567524374) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 138552693194836) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 8707800026287440527368) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 8560181053094384680996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1324114369164140550) (lf 9297861658262689251352) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953868503918762827780) (lf 1130512368053829652) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638241477) (lf 6789140487533087719438) (lf 15638241477) (lf 15638241477)) (node (lf 3277079) (lf 9003074065242245660740) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 9445840959008353992772) (lf 1106053)) (node (lf 15503646887) (lf 86871619387416) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 1071941933398343700) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 8781388847497343172622) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 9298023790048298139676) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140365) (lf 1130538757541249062) (lf 51132727140365) (lf 51132727140365)) (node (lf 9298240007368015970476) (lf 9445624759837960749076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 116559775957036) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 9445363544462503018504) (lf 16309182611) (lf 16309182611)) (node (lf 64329148440629) (lf 936838887815544864) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286299) (lf 116559910174766) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 138554572243056) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8707908112678497615880) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 8560226089090658467876) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 9445840960107865620550) (lf 4630683653)) (node (lf 1908921) (lf 98966247473176) (lf 1908921) (lf 1908921)) (node (lf 15436669062) (lf 1130531059885998102) (lf 15436669062) (lf 15436669062)) (node (lf 16040911047) (lf 8781695092272004923406) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 1974465) (lf 7527046288075924013086) (lf 1974465) (lf 1974465)) (node (lf 114912724033677) (lf 1130533261996294212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 1044917583901622294) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230220957683957892) (lf 123155503644696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 131953073193006) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 7231799291609604079624) (lf 14832803989) (lf 14832803989)) (node (lf 1135041811574325428) (lf 1044942872669356064) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873428) (lf 112162400469046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 1130511267736879112) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9445399575458545303564) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 9076861025044543668262) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 9445795942803289505896) (lf 2617319431)) (node (lf 59927477723173) (lf 116558433779736) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 138002668584992) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 9002686729286012026900) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879698046982) (lf 3211625) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 1130534362313244752) (lf 7449698375) (lf 7449698375)) (node (lf 13577380161132323209296) (lf 7231952421693516349462) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 100615985488007) (lf 1277980) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 105565330604086) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 7674584199774221926408) (lf 15101239449) (lf 15101239449)) (node (lf 1024123) (lf 1107999865461932064) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 131954818023496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 882782501033508876) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 7674674273965792755724) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 9002947957855609290808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13355901063) (lf 13355901063)) (node (lf 15906349229) (lf 7822194192156302082076) (lf 15906349229) (lf 15906349229)) (node (lf 8560226109437932765320) (lf 936838890701586468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 7231871355800711905300) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 8855220876281263800364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 1108015258624950299) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952553) (lf 8560226081394077073430) (lf 17248952553) (lf 17248952553))) (node (node (lf 31338296188937) (lf 95669054717996) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548459) (lf 9371954901322555981888) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 8707745983091911983112) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 8781397866791225835556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1315106070263537668) (lf 138554572243056) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705568800) (lf 1071941932995690510) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 9445408583757311688718) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9445624786226239815748) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 9002947965552190685254) (lf 1204359)) (node (lf 1368229) (lf 7084324427007554584600) (lf 1368229) (lf 1368229)) (node (lf 117111747289221) (lf 1130537656821645332) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 7305793436785970806798) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 112160655638556) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 1130517868027969592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 9076734914359372414996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 138550008840236) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995510293) (lf 666607513789169672) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 936839987327189024) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 139649654702126) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 129752774959212) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8781713103371979554824) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841393) (lf 9076734923155465437220) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 9445777915210640457808) (lf 11074084997)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1130537656955863062) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9003083042754686468110) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 9297933719155262193694) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130517868967493702) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788341934) (lf 1107967979624333334) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2080579607) (lf 139648178307096) (lf 2080579607) (lf 2080579607)) (node (lf 11511056563710617616408) (lf 100067638165556) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510330671253) (lf 9076473698983914684424) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 1107993268392067104) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022421519) (lf 1490998) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 1062934733338279944) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 882782497342226444) (lf 17114587295) (lf 17114587295)) (node (lf 141304358772929) (lf 7674728341350577111096) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 9076897092324469669996) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 9298239960631389061144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012103) (lf 134150821412896) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 882786895388737556) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3342697) (lf 86871016292486) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 8855355976573503766558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1504246260973486094) (lf 1153035862407077968) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16175194349) (lf 9076626829067826954262) (lf 16175194349) (lf 16175194349))) (node (node (lf 819742003801809030) (lf 95668115193886) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 499763) (lf 138550679928886) (lf 499763) (lf 499763)) (node (lf 123159531028632) (lf 7674593206973476683784) (lf 123159531028632) (lf 123159531028632)) (node (lf 2089211) (lf 1108013059601661984) (lf 2089211) (lf 2089211))) (node (node (lf 35736342749209) (lf 123158993305676) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292319) (lf 1062934733606715404) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 8707800028486463782924) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9445777902016500924472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188963496369373188) (lf 3547567) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8707709974640019669132) (lf 95667980976156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 1130537657895387172) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 8707691946493453205524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 1153051257381847148) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 9445669796933746163734) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 109962706092076) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 139650862661696) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 7674737322161552801800) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8560118002699601379364) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369412773) (lf 139654889193596) (lf 15369412773) (lf 15369412773)) (node (lf 17248559289) (lf 1153059502846640142) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 936826793187606542) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 9002947964452679057476) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 9003056051943247773766) (lf 872488965)) (node (lf 1908903) (lf 9297933715856727310360) (lf 1908903) (lf 1908903)) (node (lf 1026937276696404100) (lf 1153002877058244628) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 8560181040999756775438) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 9298113862040845713436) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 1130534360702631992) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 9445777882225291624468) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 7084369475098456277038) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879316) (lf 7674512142180183867400) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 891813885987192864) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127537679366701088780) (lf 112162266251316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 1130484879457419272) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 9076897037348888281096) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743041) (lf 9445561719338782097446) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 9445795929609149972560) (lf 13221601413)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 137999715434528) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800420) (lf 675621310113693716) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918828891447050372) (lf 3473761) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 6715425577628246376478) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 1130534361642156102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 7231862349700968775702) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691241495) (lf 98966515908636) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986634775) (lf 891787497707929608) (lf 7986634775) (lf 7986634775)) (node (lf 140204310323383) (lf 1062958370958917664) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551816850382935736334) (lf 112163071557696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 1107970729612066824) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323032608) (lf 1062926485121400844) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 141303419248833) (lf 9445615772429915291704) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9597689991) (lf 3309881) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 6715326497336932417564) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 135248185573408) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1062930883167911956) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 3408241) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 116558836432926) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 1130534363923857512) (lf 5436448841) (lf 5436448841)) (node (lf 17248952559) (lf 8560172038198548529174) (lf 17248952559) (lf 17248952559))) (node (node (lf 13745439023113) (lf 109961766567966) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 112163071557696) (lf 516147) (lf 516147)) (node (lf 761939) (lf 7674674271766769500168) (lf 761939) (lf 761939)) (node (lf 70926889558125) (lf 1108016358136594464) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 53328528777241) (lf 139651667968076) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 1130484879860072462) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 9076861010750892507148) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 9076897063737167347768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655097350) (lf 3293509) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026049777679) (lf 7084369465202851627036) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656552321162) (lf 1130511269750145062) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091565) (lf 8560172037099036901396) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930791) (lf 100067101294636) (lf 34638441930791) (lf 34638441930791)) (node (lf 131955422757064) (lf 1130538762373087342) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393365) (lf 1409068) (lf 12416393365) (lf 12416393365)) (node (lf 1466523) (lf 9298113888429124780108) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 9076689871766028861448) (lf 2056403) (lf 2056403)) (node (lf 14093889002893577470014) (lf 8560172045895129923620) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1324087980348203014) (lf 7526974227183351070744) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 55531042086981) (lf 1130493676355878932) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1107963581577822222) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 9076843027138708570180) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1409392645) (lf 3178789) (lf 9445795924111591833670) (lf 1409392645)) (node (lf 1351817) (lf 9297942723055982067736) (lf 1351817) (lf 1351817)) (node (lf 15436677319) (lf 1130504671606538262) (lf 15436677319) (lf 15436677319)) (node (lf 16577798375) (lf 8707800029585975410702) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 3424599) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174817455) (lf 138548935098396) (lf 16174817455) (lf 16174817455)) (node (lf 112713566560397) (lf 1130512371275055172) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 828744798566613014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 105564793733166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 9445399573259522048008) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980596) (lf 1107986671322202144) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 138550545711156) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 137997836353544) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (node (lf 70926889394241) (lf 9445624769733565399078) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 9445831958406169002064) (lf 7231862348606289805445)) (node (lf 1417261) (lf 112160387203096) (lf 1417261) (lf 1417261)) (node (lf 12101532526851584983048) (lf 138001863180320) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621357445551784008) (lf 7674521155976508391444) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 25840603750411) (lf 3162467) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864371) (lf 8855256897381701435422) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747531) (lf 1153059506604736582) (lf 7449747531) (lf 7449747531)) (node (lf 70926084186217) (lf 9076536757075279380502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 87421443301511) (lf 112160655638556) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 9372026952319524274228) (lf 106115288719513) (lf 106115288719513)) (node (lf 188024407867414) (lf 1071931485487104008) (lf 188024407867414) (lf 188024407867414)) (node (lf 135805928259766) (lf 1044949469739221024) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 855771350710796430) (lf 1572928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 738675560435449868) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 7305649320498383061004) (lf 15101321425) (lf 15101321425)) (node (lf 9482770506746634698944) (lf 9445624779629170049080) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 12684992677) (lf 86871887822876) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 1130494776941264932) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 7231862348601457147924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 9298239963929923944478) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 1071986464089030764) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347153) (lf 7674737329858134196246) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759301641) (lf 131951999451166) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 116561118134336) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9445561702846107680776) (lf 680011) (lf 680011)) (node (lf 114852675792889672121417788) (lf 1153056753127964704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625756950164884652056) (lf 139652204838996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806208975238779568160) (lf 1130504671069667342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 9445399576558056931342) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8560181070686570725444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268778629) (lf 3375437) (lf 10268778629) (lf 10268778629)) (node (lf 11745452199) (lf 9371765730346996776988) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710789) (lf 1062940781927301158) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 7674737328758622568468) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 696403) (lf 1153059509691744372) (lf 696403) (lf 696403)) (node (lf 16309182643) (lf 9076897045045469675542) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 100067235512366) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 8781587002582412951560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887647) (lf 8781541981979301953572) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12282355879) (lf 6346391613663047041048) (lf 12282355879) (lf 12282355879)) (node (lf 11953940561512800755716) (lf 1130517865612050452) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 9076861041537218084932) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p37154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47b6118827ca3d7182c0f951e98a3e15fa47bc27d11ee23e441f51e7811602ca8f2c6f50e3d478e303871e86170da41b185ad03890c1e1858307070147861e783d30419477e1e68318a3bb03840a4508b84fa1d2484551db90c2233a8ecc021049207928ebc0e10249475608d82eaa3a7022c06851d1811603328e7c08b016d47363a7874d0f79470637e82b88e831bd4391473d8e7a17743a050ad831242b42bf4109821247028e5c62d04194726487885f86c221bc42f51c786024716484884f91de213a8e1c6250efa1cea8e0c5a307d146fe23b857e8353061c0d451bd811602d28ddc18d030e02d28dcc5030e0146de47988e0a36b022c06751b38efa1a9a8d8c235002546be3be87c0a35b023c23b51ab85f607f2471c8d311c546a61578380a34f00ec09051a582b60bfc03791a383fa468635687dca33f03a4284519d86d215fa8cdc073104320848ccc8f30fbd465e35688c4a32b003c00880cea32710f42188ba8a32332641638c0ea31f144c47d889791de225a46bc74711ad463622e918b8062105a8c4c5e10ea21bec2bf518788b6191a0f4d0e303d146162a287c2a3070ecc1f051818b0e1d623adc7470eb545fe02c80849c7305840ad81671c7145f648a81cb123d1d663a3875897e3247409b8914972b2fc45cc815517292fc60b0815b17e145ee3a383910eb545e630e8646a2eb1d448ba51778bd210dc1ff51758dee15fa8b9c2c70bd600940f34851866220ac4788850a2e31c643b5516f81c204828b6c1c307ae0f4c06a40bb8b5e0f5c3c440b98172002405d5091879e42428b5d15d0b7145a62cf84050965459e0c083bb025a06ca8b2c181077e03140da5133876644ca8b1c7150e2217828b0c3950cca1d7a8afc5bb22bb0f948adc8b9117621aa0e1c18903851db63a783cb0b561ebc3c38625073e166c3b691598c9a04a224ac5ab22b112462488559092945663a787af22af0f2c3c451558a7e1f5440951538b4a1db2094c74d0ed61db437a86010bc1048e091800b02511f2e01d84128f9300143e587c8a2a3194c23b514f811e126c05b514d80ce43ea8a5c5bb0ef2452683b88b2900323bc40051478bfa10428a2c5eb03c9450e1e88784a28314b42a8513f8db2035289ec3172235148e28c85230afd44ee15b8380a273167c25b5137855e0c6a89ac03b024944ce1c583e490a74474429513191e22312897c23f055144b6070814ca2570e1c837c79720dd1e2e3a7878a90ab234c42a5129807a004a893c4a5224b1b8c27b5123a24618ea472c8f30fed1f463e888e497cf2fac5f3857ea247447446351218c1600f420a511f916221da88ec8f31041446e37a873ea2330aec1a551178892108288ac44b22271884211511188921092887c0e3070120a601c82e502491f4e3e98828812f063404b4285850a09fc1c0510da1be1002880c093019d203e880880ea2171f5c40a508d8c0a1a12445d08d1115442632686a6a20f1d3c10686290c5a1e2a882c62f0845202e2ce880aa2070e9c0d35101920a22ca87fc1190212004a87ec1050226004a0d3c5a3034d43ee3158426a1f343a42dd50f78c5e109a873c18721cd1fb647487eca1cb061c8724885920a22123fcc8d30ff1234647488d0a1eb1bd438e50f38b3212ca878c59b074a43be3a6876ca1db23cc439489b920a226a423c847113543ae40288b48faf1f5c445483791f220da874d07f1169228645d88a08fab1f5444f50db830e436a873c5a721cb0e740d450e390ee22c441350698b4e41a2425c84b11de201a838c5d320e221c286dc5a921b51e163a78784a1c318ec86fc87311e6231a86ec189031a033a86dc3ab035143663268682a1af235436250d5909623bc47d4847920a211a869c61f0c8d43462ea873aa19f17742ef86a6a19b17542eb86a6a1971f6447f49038c4a1cea46ac903120a235246cc7d711b142961c990a4a19341dc47a50c78e921a4c3ba50c58646430e1ba8292a18302b40d450bf817a0a4a837c7490d2641ba85ec82b11e221c285dc4750afd42e63a683a90cfe1dba849c747212542de02f80cea16b42741f150b390ca201647c8804a16342741f050af81960712856c0e90385212647c8848a15713fc29f40af815e07c413750a980ce108a853c661049d42962ca86610ebd428e15790a184660e841c0509f82fe16540cc509da0fe219284dc4fd0afd42661d1810d07d1425e0628956a12b06a40d283a30249424e2ca875ca12306240a081c2a11f17ec32348bf8c0e105a357c81f0d5b23c441540d58d5a176c35740d381a6003406a486d921e0f843edc7db10d921163ed88448f8f1f1c45f85d2a117422c3bc508d91b6242a845c90b1083236c420508996920c9c59c50878d2e08c4362827d11aa20f6482883ca10b0384009508383120712840c1ed0459235e362875f11ae41fe47c88f6a0fb218c83dc905101d41e648688179176205a83bc905120541d61b2831aa0e7174c462907191e222fa837c3b70ef241b61f2906b920624144315069830e02c4405c3a703511f663ec880aa0cf25dc04e89d2a0cb13842dd41a7830e043c0d350638bbe176c0c481c302821cfa1f4c187034d0f9e1f4834d07cd41860bf8589071207640cc505f83020ed40d9505d8d2e1b1a82dc47309612de627084d916f1416619583b107cd415e32c837b0afd) (ReplayFast.packedGroup 6 0x351c0208f631eda3aec8d186190c2e3e3c7c586d52491491e3109246a4931884634844f0c8e17642fd85f90e721cfc7c68f8907a21df418c8f9106ca1d5c3b48b72a35f49dc8c68f7480e33e1c03886489e0f1bd439c4071844e08a47bd8d47249601c23fbc2bb066901c67b6804100e2019402f8f631c064944926861b249101c69288f6d00823aec3fb80711ec51fde0af92a280e33db475d815f24a20104003800f00c2380c78381af00e21f7c3f087f711e623a4439881b24a614e426581211f1e3e2c0c781dd03be0f6c1ee85b11f221b548d7526d8bf219343648684a4a749dc92947f79cc6036c0308e030c463db43ef88f310e61fdc29c8f8f24f2116c7ba92a50a16100407f82cb0bc617bc7c68f890dea132c93685e0a4f3188c94886f5040a1cfa925cf7b0082492c032805f1ec63db46a38e030c36054c9289249a40201d413882770fca3e2c45892790c3a1b544188f8f24924aae2ef86aaa497492c7bd52a59cc64a947c692a98be64a9e2888400a54b17ec37a87230e3a1cfc15783a505cd4a8e03a91a12541492e75d81531a8e3db4020925100ea1f94458883124964a8617c9254a53f05d494ec02d0109114e310845308454a467318f6d1f1a0bb41658a248c933e1c32492911a8d4a6e73181631e0d4a6692a929785e6053294ac5a303494a4e2eb86aaa52311944e4528f835e281a3fdc8f10ff54a362e6928b85f207f293bc52b0a5a49dc7ba528985c24a1e2968722a50b0a041c0528385ba0b5c1c052818c96199a93fc6fd0701496613880d0895b12b424f857ea48f17f49234a8b8c3e4962324cf871516192293ec28104ae49ee048823c90ef0fbc43b5279808e0bec0fe882b11e21f749288072a4ef17cc7c64a8ba4b62a2a6e0c6f907010c56188831507012a2e7bd80491516188c30f8f631f1e494403987e5116220c46e04a8b9ef62a2c7c7804924a201cc3f288b11062085c7b18dc1a4aa0bec6e04a8b95163dea6e0c2271ed92a2e0248a8b0bc6494403987e5116220c410b8f6324921bd47c685f31eea1b748c34a8b9f1217bc7ba85ed1f1a178c63292770bba116c294924f082e451c38e87231cc600dc2d283a51b8206ac54581911e0d49de7c485ef1eea17b47c685e308b6461c2948417228e00dc2a68599096e15bc37385caa4eb23cc46085d2a30b1a5c5c448778ec6461438e47d18fa221da939c77313d949c6731926f82c23c1a324cf8724b61922936c64d1f15499e02391ab8c3246aa03cc64d0d0901de03b800100f1491e2228646a25b00742004649a48e3e1c93486491ec51cae32686aa8c933dec928864882db05b489646498c36012403987df0fca23cc45888c1106249540fd827124ce3e3c39585d30c921a647c5926b8d92187435552678c3607ec1389266a4d3085c7c352678c3e49242ef86ef0ba61a647c586c90d55499637a92638ec61c72923cf8724b6491a930c8051021497e11d8380a3334664439525d8c320bfc0fe525b8c4249662278422a48f3e247c392471ef5495e7c584cb1c05493e01d924ea4ab186c0fe52538a1614ac2008f74a48f491c925c2171ec5491e024925100e61f9445888310c36491c7c7853903fa3aec17982fb249605cc7b65251802a007400c9250a4973e3c30d8c690fbe1f9447988b1118220c40fe81fb0e5609c40a585d30c92192c7c5861d0d561ac436883d70b5e1e1a923c61b0092492c75d92530fca491c45882f3106207f2929c07700e6055c00a801d24a3398c7ba852b0bfa493e22d8416a347057c17c91a300ed492e024924b02e60c3c0a680e11cc600649238072a497186c0248f6d24960bcc0fe882b11e21f7403b924d82ce3c1a925cf6d2496054c0b2814d01c2398a925c04900ee491e30f861b0fbe1f9492388f311621b5446088311f16492432586ef0ba5492630d81fd05e61cfa923c61b0fbe1f9447988b1118220c40fd82710e7e177c37786ab0ba6192c7c5524585760cc2921c73d24830f5c2d781c2a47f233431d5215a42a20ca91ec2f9059621448ff523b800e181c91cc529082d48de295812084ab099412a8380a46b001c007852d05c204928fec15d05f204e48fe81fca4671cf439f8625092948c62b784b0a38718943be91c3245f177c354522d84d212bc05b522b8bca18ea0e2c6250e8606f62ef86b0834314ac8b781a100ce017c0068c6918ca07141f581bd07a648ac05884190bb2175c8cf91bea457380c7bd82a90aa2172c36b84cb1f15071663281c50b5a15420cfc265033e479a914c6830bbe1c72913c765070148964f2869313d9488e15d8722a44301a4882521f8dea181c2f0521d82ba3c1a90dc6070a52463290cc15b1e0d485e17f91fea42b21844678636a42710a4221863b0bd23dd2908c01b002e3702907d1ef00922334906c075241722c43f252098c560c8602e8424863f0c7c1b68320a40f00ac8e7520585f607f48cb863ca407001c0a4520183f6468403a51ff8c2a01440fe51fd905e1ff646987fc85e3018c211411d83da0474176c2f106ca0bb28fdc4570bfa191a0a7c5690ac60f443c3414b829e003c0a551f9876a45aa393c0e1023d1c8639385d90e411a2e00880a721291a1e34585d70d0d47de2cd84f30f62172a8fac4ed0b3212ea8f9c8fd1073236c41c51f1834a038484a483b90de20ea8f7c6130c75)) (q (ReplayFast.packedGroup 6 0x46ba038cd471eda20cc7bd80712535217645d885c9a8f351c7b151afa43a3aea731c2bb024920ae415929703f920ce73188329f1b00b48bf4f7588ea12da731c16d02ea24aa038ce6302da05d403886130c762314478882b10ae3aec02c80e124a5398e0b680710bc617a48d74c678c4a4912631d1970c7120ce0b6883302f224aa470c0c5140d21ce8d8838090673db473180711ef605b4419842d1eea486c7c6887302e23aec6a3923d1ec521ce7318f6d02da01c47bd842d1eea486c7c682cb05da289a419cf6d1cc601c47bd861302da319c63188331d7605c44708f750bd2351c7b191190a1f47bc286c027118e23cc43983ff0802143c286846b113f158444f853ea23346ac7c8d1970c753e2e00480d09a8f08540b648e182da486c22e92909067398c7b68f7b02da20cc10a8f62919f47840df483380e205b442b923d10663e34430921b119e3dd42f491ee8d17169c345416d9a8e01c40b68429086a3dec7c58041008e23827c5cd4700e205b421d8f75086a3dec2148f8b0a5600ec20b8f8f8baa107a7c5cd4700e205b421a8f7b08524aec6a38e6300323aec0ab80711a8e05b421a8f7b0852380c7c78f8b00d23d8c94c92169f1701c46a3816d086a3dec7c4c4290841380e315841e98d322d444ac8f91129319685983de8fcb22c43f280769223019c87b48eda2ea467c2bf4877850e474a3d1c06921ed1bbe072857e8a5f48bc39c41a18a5e47a20b6cd470dde05b402387a282db1bbc0d08d4700e223b475d887712223e3c308816d24dd0c3613b81fa82db019c0b9807102da0bcc1868f6303fa20cc43088cf0c76484c93b8552922321dc0d088ed1d76019c3778d47061e49c492b4877834223b475d80670dde05cc03887e70fca21dc43088b11ec6233c418861503fa0bcc0a6800b0c76484c2f185e70bd23e3491c8f7491db351c90c81a100e21f9c3f288611162233c41888771ec6185490b91ff1f1e0bcc315911b1f1a23262f3863a90ef084c377cf6d249a06846a380710fce1bbc4308041008e011402188cf1ec63aec701862f050e10948e588768ddf068403887e70fca218445888cf10621bbc03388c91f1e18448d5921311c344147b148c980e218ac85492130c1e18547c592b31ec51bbe3f288b110621f9c43088cf034201c475d88571ec601a431786ef084a21de9578f8e90af185494546efa56e0682184c65124f906867bd88571a8e01243778f8f11923aec4888f6310ee0c2442b81730296351c024921100e6005400e80191eea398c0d0816c861301c43098c6918ca0bcc184830524aa20cc43088cf11da4ad48f7863d1f1a173c2f185e90d661ccc7ba87710d2614a47c580d5219e0a0c38e8723074a0e0243bc9111ec63dec42b88c91d7605cc3778d47009201c4309863318d21f9c3f288611162233c41892b523de48ac31e81fd03f63e342f185e91f121acc17982710d2e23847ba814b1f1616b429480d50e56154c1eb85dd10ee1e1a488cf7b0426215a470c5550aa214a423348c98dde3e3c29c8f7a8f47084c7b146ef9ef6215c6a3804900e2184c9328173061e1cf43b892630c4a1df439f911b1f22177c3778f8d0bce47bc46388c5119223cc47888e911c220ac48892b31ec607ec13886ab0d661b3c7c487570f461c341ed9118a5670a248e5526390ae0c3c6a38f8b24c601dc2658e0300be49c60b69270a4c7215c18782131ec6351c02480710c261f9c3f288611162233c418926303f549967bd88571a8e3aec1098f6324ca486690c9256a4cb351c02480710c261f9c3f288611162233c41891ff03f60bcc931862522364acc8f752638e7a09c4038861318d23e2c13b86971c0618e42f185e70bca17a47c68f891eea14a493280bb01a549366a3924d24af01dc6a352458efa1ce242bc0710c6608b47b68d4710ae491443087e7249a01da908d21100e5491603280710c26233c476924523963e3c95a91ef245618f47c685cf0bc617a47c48f750a52495c10685dd0c523e2c35c92631f21495e35982f3040e1ccc39586931f15472e03283172395215e7b68d471d76057c42b8076a48b0a1c144925690af351c7b68ebb02be01c4319822d0fce1f9443088b1119e215c29c8f8f0c5a47bc2f185e70bd23e347ba86f50a521cfc39182f324894ade31592b6a577019c21052b98a5605dc2a952b780d2109a44fc89f11de22a295ac5e723dd4ace2f38f8ca36719348d9526f9cc600649378074a5631d5c5c352af8c22484a8edc7e723b618e292dd1db0fcd3e1e21484228bdb019c92d451d8a3a15fa038c5ed1f0e188403892ad8852107a952c06908454a8e0b282cb10a114462f985110e1d214617d8851235517b695185ec8fe323c43f852a3844e3e1a934c01101ad17b67c385ed0452351a2f6cf7b00e23e1c2178f7510b217b2928c5290aa521662fe88588bdb3dec9348f631f0e3db492880551cc605942f6861f1f1e230694c91aa8bdb3dec9348f631f0e01c42178f750bfa3db492880550852191c36a86dd1f163e24325806f0c3601543ef87e511e622c44608831235649547c782f30e7e1bbc37a85d30bda3e3294cc82b11e21f740375279a3561bc4473c8330e1e2184473525380aa4a62927c7ab249716ac2e552498596267242cc52b249d1926482885906c101c67c3864900e2089c033805d00d2) (q (ReplayFast.packedGroup 6 0x86c0028de1044a37f4490815d1bd1255e29584168ffb49bc10d90a300e208944ab421b80e21ff47058dfb00b6441410d92049c17428c3fe8de100e2382c932841d1c01382e9028e052402017490491e90c2a486c7058e071c120bfc35d85e7242a47fa3fec2150ff93d961b183229e1300c475cc5fd08291ff611487fc919f15bc2e547fda4de01c446782250ff9271630a861b1ef9233e7b084311ec91ff6038926f1ede428c3fe800505f23dbc3fe8f0902ba06bc48e89c512290016467926f2146001410a8de11bf601c40a98e0102ea37640bc8dfd1d7208a47024eb98c36014c42b923d105a1ab470490ed118a486c6ff80271d6f483c26d9176919f49bc00290a3119e05e4038821b12af130c75c8f051ed63d840d782f912ae27144d248cf80e205d40bc88cf098601c26dfc39d07d1233e75c8f7d1cc23c147b5804b01b606bc84a8f6100b6233a6cec3c9037d233e4ab88cf0c523dfa4e2c3cf037d0016038800524de08a47bb49ab8da2191a002d0a300e200146f089ab045248124d5c15300ba444c8828e051bf605d40bc921b1bb237f491e8e088fdf187c78347e9826e26b2002c17524de001401590a300e205e43f485fd082e151c8fc8ebd035e498c0df81c10b5e0f3c39e87ef1ed614e47b847e9a436428c038926f02f20bb47b787fd1e1206bc3f481c1037e0f3c2d7927d00e21cf43f7c4dd098626ac17e8f828fd339942188e611f020b2c55d400582a6428c038800502ea1fbc3f48d9d1bfe37646f484850322271449e881d8b4e06923f4c07124de1fa42618dbe8fd301c4851800502ea49bc40e8ebd0096022401184850986398493b80db01421f143f4481d89863dca3f7c7ef2402499492647efa4de3adc2618f731b7e3c1493b8023090a02240d780a10fde207426e81de9d6f3ae42158eb69d7f15d42594ebd89863ae2448c89110e93ad617c89a49d673af475a8eb71d7e3acc2f4804d11d518fe31f85cd0c7949f62d681c0a4ef36fc78281911cc1001600289c8a4e314c445f526f80ba1082932c05d2225498e26e895ca4af16bc0e340058452428c038926300ba016c90280051e1139962618f7c9b8711d404b47fd9d7a10c475c400582f23dbc0ba815324ae10c40278ebd1b863d9473282f901b606bc044801f02721ff400250c5879a4312931c07124c6106c2619204a4c7428c0388225042a108492bc1531d723df47b78f6102ea486c730923d1f0149563e78830a4a712141ff50a380b244640058171029205341e790a321054936700842b1bfd491686f920e9eef3ddc7be84371ee5443690785e9004e4432907c5e90c713dbe7b784311ed5481670284311c01480670284371bfd47f62429176a3f3130c7824f77886210ac7bb51f18c061052380c7010bc13c2678484311e09433e8678738a2f343348bc51a5a19e319a8c3c3cf22e316b484151618b3a06927bfcf7f098613047034f7f9c0213147bf511980b205c404250c18ff20012857c0bf0f91429e2c485b8a14b01148d250958c2a47f282bc61524092416023920091f310d490748f3830e47c2478c1d323f123be0c3909491d7185488c48cf8312233a297c6250a5d23a6023885091bf1d4c82b48dd872a429a46dc0472545234e028928c9187015495048bb8e8e458245cc74d22e11db63b68494916317f48c3419982fe06620dac181036922be2d390c08ec31d1c3b0419b82fe066a0cec17f033906560bf8194832f05fc0cb41b7830206da0d9c181036506c60c081b0915b0f4c857477b8e921dea3bbc7490eed1dd63a4877490df1d1c852475d8e8e1d723afc7470ebd1de63a4877881bf21bc06f481990de2062406c86f10191fd645d87f490c322ec45c47e790c21f9a3e7c8b10f9d220e46d8882915323bc45447f391f21fca1b0c8f906c11f3647c87cc910323e4440485b920a216a455c8d311d52076469881c912323a4448481b91d2206a3f5c8f30fd51f1647887c48de7237c37948a991ba1bca2e9c8c30ba515864578560914f22a42b048a59156158242dc8a50ac11fd645685608fe7229c2b0436190b60d8206fc7f501bd1f363f980de800b1f3400247c58f8a00123e7c7cf000948a63b18601245148e62ef8682a46b061c94a522f8c4e107a90ec1772469486602a9254a3731d448dc51d98be247628a9c74d22a5455e3a79156a22f019c88b511180ce4442405c187101503b60c580ec8e031d4438047838e9e1e0a3c3c74f0f0d1e263a78788a0bf074c82f41a3830e068a0d2c187034906ae0c381aa8cb31d4c32c476b8e9a1daa3b4c74d0ed11d9e3a68766838306240e041c78312071a0dfc189037d1dbe3a6876ea1270e5c84950b98c5642a205dc74f01753dee2d290b89edb013c02a8dfa9ec7129c20a4d4786ea0dbc18d416d8322251a038c16d1ef601c402a8d46906704ec009416d9ec605b4419805908413d8e228816c9d7718547c881fc90673db40b6883300b63aec0298f631ef53db60b6883300b601c47b1c62f08a2108a419c8331ec521762b0836110ba22b27b1cebb1ec63db417c805100e205b48d7831f135d484e17c8a2ea42301748f4c627084547863088f91242d46be2289208a2631934340482b8c2620ac89891eea14716b42aa4f8d879a428a038c071106708940b6407190663db40388429253605b47b681531f1a) (ReplayFast.packedGroup 6 0x38ac95bc62105e1214e4298330a56b04d46c880472567085c7d347f98ff203fa957c61703f54a661138fd3254e413410b8fa70c2e04d46c8804704423e541138fd3253207ec922827104ee3bdc9578e2aa53304d46c8801b25314abe02f91d2a25f44bc0f152a7826a3644951c1671ea94a8630b8047253709dc0399297a34207ea94ac1611ea94a4622582f0a51b4a9c827528b888a105293bc4cb1c55499609a8d9124c7056c7aa46358c6a0ffa92cc05701163db2926c027058e079a922c0512515482644b88a6a3fb00a421691fd03cd481622988c6a3fb447446391eea27b233431f50fb90f21f4c0f34f7f8bd23ffa19ac2c722e6214c19a4f6f894e40d24d5c61d135504d609a92089d6b130c80e4a2ba03a130c81a4135844a3f4c09a8a2b1d3208a410f90451f2a18548b985eb224504d609a8e2b009a28ac74c8f7f206a08947e98eb51ffe009c10f8f950bee0b1c0f3881f0d5a08a4822861510ae10b40fd8ef7203a09dc888862720993ad675a821f1f293ad65158e99085208947e9921b209e0b2c09a8e2b009a00942fa81e7103e1ab475a8f6f10ae016477b4f7f885208a411290451fa610c421b901d1ffe01747b74a2b9456407402e8451253d28ae0ba802d042a3e9c7bf929f044a0164114821f1fa60c7c77b90451f2a230c2f5882d223a28ac218842d206a3ffc938852b209e104c16484a703ce00846eb4a2b85f228ac0ae8f549eff118c81a8135098638aa229d11d03cd099602e8452826b015c1149045227a3ffc90291fd240a44f47ff821f1f2a08a482282651bae00842f582251fa6085409a8f7f21f600b481a86b31d3245cc413911f07fe11e427b5205a27a3ffc2148081026944f610f8f95045241142f59245044a3f4c10a8fa700ae48142148083088e407489e80551d76231417c8f6d1dee00444155205844a3f4c114904500ae08547d38f6f806248123fcc7f9104904d609a8eb58452411209ac13504ca375c011817502f205c474c8fd31dee036c10a8fa7063e014442b882d0f92021c7b78eb4a48b1854904c2151f4d04d602b8085045208548228fa704ca04d430a8dd7002244f446388c521da3db410d901d089a40d27b7c05708c6114481a901d04363db4438413584ca375c10a8fa70c2a04d481a821b21da231c89e47fd8a5a049209ac2651bae0854112821f1f2a00842f58fa71fa6015c3fe844d0106407402a8f6f026a20ac77b47fd8bd6185404287fd1d32448c8b952018b9241423fec16b1dee014417c87fca1f700842f58fa70c2a3f4c293920f206a231c46290ed223a0ffc200917303ca079c2858e99013a0aec01690fb00220494041816b1dee0c7c75a50fb805a015c7b6901d089a0214009810112790996015808b04ca40d487d8215044a087c7d38f950c2a48047ff843723c148067e98057240210a4902c08502a605c40ba921b1dee3a6491e904ea40317ac30a8fd300ae18e446388c5119644747b6885522e6407474c844724e20214827815302d60b2419882f91ded433e08688778746169c1f442658116015c8d2904d0c1e00ac43b821f219e3e549008fff094e481c8de841300260994084520180ae47848fec42d084240728f0c0290bd618e446390ed223a0ffc0f28479047e481a43bc08b00ae10a42268459203a3ffc7b78f6d10ee3e9a7b7c5e91edd433e0458057042a3e9c30a91e10852433c22c901d1ffe3db44628f80a3c3015c04591a5209a1ae482886b30b9213ea8d2c28d01a144f610f8f950bd618ea867c057089a433c81a50fb80ae433e35d904d1f270a348e94f7f805e00b40158f951d32375c10d88790fa645cc1128fd29cc700a420081e70a16398a7bec429088611247ff90350d76483a25dc61503f512d625a856709753dce3be91a49ee31ab47b6921900224a5a09ac0550d5a3db490c8087026a1f127b6c61b00aa1ab492c81fa8a4f491410d45078a0e1bf4076451d8a4e147209cc0db02b204e27b5c50b0576048a7b4c62d22793d9e1c0825d84ba3d863288e009d7b16e43f988b49d670abc1734e65856e46e2705c23b0bc1382629884189c0b176c3404e01811a08f26ffc47b10b518d686f8634800b08540024dfd8c4a433a6fdc48322ed37a627389e49bc3136c4f24dd987a20e025edc59b0ecd2f663018680938b201483040d9860a0532060c05110ad01f63138426800b08a40028071018238142618f7d1c0a01f46f440c181820894002842901b237ec6fe805105f23aec2f385e91c12486c6ff40d98182001403880d91ec201f47b3450f84d202e206cc45d01b208947b485e900fa10a48f08f71098643ec7b540d9809610a417c84c308a21ff47b940c1844a001403e8083085203045ed8bd91bc237ec7028dfd08a238047b6845d1bfe17a44758ebb05e60534070850f1bb10306002807101823af4112807d0852111c87d8eb28183001403e8083085201c47058f7f1cca01c47b089c5009a01c4060814d05e63e4c0fe40c1809a01c406c80e11f2603040fd51f987ae428e2d790828183013403884c31ee639842f480270c76231c06087c89f271ab446284c31ee63e062f4863a9eff11740024f7785e63aea7b3c4c5084e189c7b34f6f918a47ba7b0c4c31ec1382e22880049bd3131421386271f251ff62f48eba800b0854002421b804647f2002c7fd2146)))) (q (q (ReplayFast.packedGroup 6 0x4b5e0479150a27b01cc905913ca5ab184c21a801b254b17ac3fc5287847a0e0232ac65504793dfe7bf821720893dfe0cf86291c5604d46c88f7f250e10a421a92a520394a1e09a8d910086083c7ca9201803601ca888c01d00e93dfe7bf904d841e3e527bfc19f0c5217ac7be901d00d23e1c90588cd1efe1acc31f4f7f833e0a2409a8d910c5217ac00d87df223a079c15d82131fa64a6c82791731efe3a627c5c0e50a113dfe0cf86ab0bbe175c9434f7da416233409a8d91086a47ba286c5df0bae1c8a0cfcf7d1efe3bdc286819f1bae41347c590450c1e04d46c888cd2416498c715805f222204d46c8819f1bae14349004f7da09a14347c590451efa3e542f592d6a5a32444931c017008601ca7becf8b208a3df47ff85e90a1a498c826860f12213df68268f8b208a3df435d903524c6482c466850d0c1e182c01e8455082e14a4464904e9efb498c90588cd0a1a41347c590450c1e483c31c92d11ffe178c2f39035007a413c2608529203a3df420b52639efe3bdc286819f1bae41347c590450c1e04d46c892630082444602380491f4e407488890350d76149c7ff910588864412888c62f2221498e28681351b22067c6eb923f802e01ca7bfc50d026a36440cf8dd7002e0114931850d209a3e2c822860f241623347bf90350d7618f27bfd20b119a48fc7ca92d10d663dfa968c50d209a3e2c822860f0c72483c2f185e71ffe413c22a92958a52414601e84169eff482c46687df21da14348268f8b208a183c7bf85c920a21ae490789c708aa3ffa7bfcf8b208a13ec94a84551efd4a5628681351b22067c6eb801725a148fe09a8d91008a14340cf8dd7002e41347c590450c1e17ac7c49035247e18e435986b920a24a543ef90ed0b924b4627c84fb08f211541ff8ffea52b143409a8d91033e375c022801724c7498c03a523f808a480600b91db919a46f690580729f13005c30786bb0ff3476c039450d8ff2143477b47f99f16411409a8d91087a40d421a9117203914360cf8dd7026a364400b80450a1a498c037450d826a36447c59045086a40743ee86ad0ff23e2c822904d00d2018c28647f9826a36447c59045086a3e2480e450d9f4e49dc715419f9f16411409a8d91033e10a421e8435087640d480e8fff006e129c8de91210826178c2ea86071f2a142c2959111209e006c74c8ef7059a055c06d82598ff2079a0cfcf8b208a067c7ca85eb209a183c28682591223482c91f450d8a1a407409a8d91008a011c77b89111f4d096612c813500e636420cfc259026a36440cf8e2b008601cc0cf92d11c55067e0cf8e9904b2143480e8f8b208a04d46c8808b00c64a5496a80750fba1ab490052d5826a364402390f71f4d4a5609a92951b21067e286901d25aa067c715520180c6034421382710c5e48020cfc03500c6022c00980e319da33a48da80d107a6067c94252d5826a3644021825900e64b4609a8d9100863e2c822904d0fba1ab41078fa724ef09dc25d42598a1a407409a8d91003a3ffc00d8f950c1646f481a80011f16411482684c51c56022c03180d104e2096446286ad09764b7212cc1351b22006474c801d1ffe006c7ca850d203a182c8de9035209a1314715808b00c644a407180d1236a0f4c7c590450d7600543078ced19d218e42f3904f0a620b9439081f3075209641c051bd88824b22286c1351b2201248268f8b208a183c6738ceb237a005401b803500663ffc7ca8e990bd249dc31c88cd24161434962c15700e949de09a8d91009249dc905929500e949de7c59045209a1ae482886b30bd220c4413924d228a3f4c11f83ef0552084c138920189763e9a8ded04d24ee04d46c892d1206a4b5482681351b2201247c590451eaa131c96890350132339c67592011d32058403a87df21da44749628fff094e46f48e7823f074e45141f48f950b46182c20c5201a09a3e2c822860f026a364402484c725a240d404c8ce719d64b6429692df1ffe4b1443c90ed0fce231c03a920f02a61ae49008550a5bf115493852c58bd24b1296ec2871f4d4b6682684c725a23e2c822904f0bce40d404c8ce719d64b6446390ed258a3ffc253845525b714ac3e552d99f16411482785e7209a4b5e307863aa5ab006c00e8f951ffe4b4e305845525914b46260904ca59f08749538fd2a59b17f422b92c8a59700ec93852c9806e3d8a962c40107fe162c27f92c389264af644188a4a5370b249625299826a3644039806f02be059477b8e990bda216480e842f1ffd3e2e82681351b224ad494c8dd7002e088411382171f2a3f4c7d38617253610a47c58e2b04ee07ec418920b00de132c0af901d1dee4ade03391129f1710a47c592b720393e2e21481351b22005c95a842f1ffe17f442c8e99058e059403787df0fba447435681e703f649142fa82711dee413c02f85291f16105a94dd04d042e3e9c1138fd3026a364494c8dd7002e4ad495e90350dd24a6c9618e2aa58f17dc1ff52c3a09a185c09a8d9100e6468c3ee8ef70d5a07ec13886970d36034c4f481bb03721e2a948c62125214a6e30b801725354af682682171f4e08847ca81351b224a646eb801725864a8426092bca58b17d40f352c3885204d46c892991bae005c95a904d00e61f7c876925325863ffa929c5f724a54b0e22284c120394b062398658a57f0abc18e52bda03a) (ReplayFast.packedGroup 6 0x28ac09a8d911c56010c2258fff003a01cc3ee86ad1efe3e9c0cf85af029a019c80e861b098607ec81a8f6b84e244fa75ac271208a1b5497747e39fa628ac09a8d911c56010c2258fff003a01cc3ee86ad1efe1f8c7d348579fa604d46c88f7f1f4e17cc7aa816710ae3ad49098ef69d6b215c2f98e2b033e052c1e983d71d6a4074261913f20693ad62f9885701460384469c0670299215e09a8d91145638ac021844b1ffe007403987dd0d5a3dfc7d3819f05e60f341e881fd0c2a411436a80d48be73f4c51581351b2238ac021844b1ffe007403987dd0d5a3dfc7d385f30fc73bdc46191a310ae40743069045089e107a2f9c16f01450cce2ef8722865f3f4c51581351b2238ac021844b1ffe007403987e11036028c1ed8f5502ce17cc1e283c9065e063c0ee81af1dee05bc0a5432f826a36440b383db145638ac021844b1ffe007403987e310aa028c7bf8fa7065e05bc77b82f9066517ce09a8d911fa63d540b383db145638ac021844b1ffe007403987e1103617cc197818f03ba0a6c06289188be7028c0b78f551fa63dfc7d38e2b1dee0c7c0df82f9035e254a197ca2b026a3644715804308963ffc00e80730fbe447487680a3065e00e47ca85f708023dac0f3432f945604d46c88e2b0086112c7ff801d00e61f8c42a87df223a43b40518f7f1f4e234c15d832f1dee03848b78e630a163e5420082e50be6413a197c15f05f20cba469ca2b026a3644715804308963ffc00e80730fba1ab43ef90ed01463dfc7d381230e4e142c77b88d3080128ae0cf81351b22112c7ff843b208a187421792ad2039121e1138fd28897028c7bf8fa7026a3644715804319ce33ac2258dd710b214ac82284871f2a006c1398073085210f47b787ca84e717ac00d861500861f7c3ee911d0d5a45140f384bb03fa0ab41c6827304ea1fde3248835049d121e051803b0a56112c6eb8e2b0c164b644ab84a71455112e2259045014600ec2439271209e179c7bf8fa70c2a04d46c88e2b0112005c021819f0a56105c20985d50bae182c23c8f950fee1f7c416807303f610f413890350db21aaa3fbc1351b22005c3f5911d01424a6c0f3818f1fa60aec0bb8122890f3dfc7d381351b22112c82286151c5610a493187dd0d5a010c0fe920b119a1fdc2438fd28ff7177495547f79efe3e9c30a80a300760be477b863b01c2178c2f585e71f2a413c172853103e64b648348126890f3dfc7d381351b2238ac22590450c2a4bac931444b90b2028a0c9c86307c9028e74c81351b224ba47e981651efe006471580430146064c243903500de1f7c87687fb208a08b43fb8fff0436112c6eb47fb826a364400c804302ca01bc90588cd01ba1f7c88e819f0c3a08847ca82c703ce178c2fb8eb51ffd04e63ee87fb0d5a1f7c17c80db03ee42bc09c47f7826a364474c801925d23f4c715804302ca01bc3f188550fbe44740c980a307b645cc3fb8f94890f3a64978819301460f6c09a8d9125d23f4c0b28f7f1f4e0064715804300de1f8c9058855119a121c7ca87f71ffe0884822861508763e023fbc03d0fee47aa243c7df223a04d46c88019033e0b1c8b981e7208a17dc30e91fb1ffd112e3ef911d21da04d46c880190896178c2ff928d08764112225c0350fc621541ed81351b2205943fb81f287db0fb41c041938542028e74c81351b224ba47e981651efe3e9c00c8e2b00863e1c2e6844b206a01bc3ef87dd2416447435688cd03f607f4138827304ea0bd406e82a9047e028c8978f9481bb067c09a8d910d661b54822843d0c7d028e09a8d911d3200649748fd31c56010c0b2806f0fbe1fac6738ceb047e09846eb80890146027c3e4847d090e064c06e885c88973e1c2e68e99026a36449748fd302ca3dfc7d380191c56010c978844b00ea24143ef82710fd64474154823f225e3e541108261208a375c2f480891ffe028c23c8455224144be16381e288973a649788f87026a36449748fd3003238ac94a904525321f7c3ee8221223a1ab47ca844b058e09c489752958852178c2f485eb0bce3ffc7ca9295209d3e1e74c81351b224ba47e98165003238ac021806f1efe3e9c95b90450c2a3a6409a8d9125d23f4c0b280191c56010c3ee920b0d5a233442b8ef71f0e23e480e4f87833e189c0338f870c754ade97690351d324bc409a8d9125d23f4c00c8e2b25321f7c3ee911d0d5a4bbc138844aa53304d46c880432531112e7bf8fa7026a3644715804303f607dc30d82f9203a3bdc22592b6a5e31b640cf52ed9d3204d46c892e91fa605947bf8fa7003238ac021819f00de482c46692ed0d661b548228615087a18e2976d2e91fa63dfc7d381351b223a6400c8e2b0086059403787dd0d5a1f7c88e92ed208a4bbc13881f705f23bdc26185ed20394bbe1548221047e07947ca52ed826a364474c80191efe3e9c9748fd31c56010c0b2806f2416233430a843d0c754ba674c8227208a3dfc7d38615026a364400c8e2b00864ba403992eba416233431d85eb043a3e52828c60b20a14ba609a8d91033e10a421a922f20394b9e219842f206a3ffc36991fa9cc717dc73152e587021be637c82b89d6b191c2228eb4a51b4a349268f94a51b178c3058609251a3ffa524c4d914914b8e01b841292af110c4ab52e18bce4b7e00c92dd82ca23e289ec01722794b66305803d0831)) (q (ReplayFast.packedGroup 6 0x4c4a45dc585209a22ea99bc4ff10b54cd60ff831ea6671eac997c6a1265d1fd63fa875ea663198c976c4db25d94cbe1ea8788a65b167484c532b821a4c9a994c59b0b561e9c2e5532787560fa2992c3ab21b612a48a9506ba0d61dda991c3cb0f5e4c6a986c59b261909e641e8278a6430aac1c0531f873e1ed40ee531d873e43ba980c3c30e5e4c0298dc399068a0fc298cc231018a09f2712cef1035e3892975d2eb11f54c5e1e18778a62b0f2c3d483f0a62704340d1531189ce4072422c27d108a134286ac0ef21a94c3e3da876b21de0cce30083330d094c363da90eea61716443af47f784621fda984c0e5260f1bec284530587320fc2981c1af1df147168e2877aa60304dc3bd92ffa0f206da925c7af249520d632488350499210e13e82c1902e210a0cec2c103394bf62788599249d4bee30486050edd4be6118824ea5ef0eac87752f58b2222ea979c3ab034d4bc62358492a5db1e5c97652ef8c0201e2976c3b725314bae44b8516a5d308248ef45d38f9e174a973c3b70eed4b961c887090eb9214e429853ea4270ea490952cf878647ea95bc1eb05cd4ad634a8778a56715bc25b447b90b6225c23d8512a55b180c20b47f58fea23fa955d0b10eb94a9e1028318a54742743af52998d26407294ac59b0ed51236235848ca51b167440583e90066029408080129d6b0e4475a875ca427166c90952718b3a0fa2934c6250251499683b87788a0b14140765223901a2262909c7b1209d47ee3498778a37b03140db51a387361ea4897d0db0b5209a487750d783d60ba286ac70305d542be23584d0a10f045417550858d2a4072827c67721dd413647f904590c216d281ac2e10e41407686b87789fff2ed40ad8c2e9ffb442c2684fd38b5a42427d3c84104f5348e3a4872f055a348a7cac3c30eee3e1e83c81b49eff11ac4454f7da1de196c2494f558d361de277bc0f503313b0e2ed86469d6b4354169488b8ef2222c2684e99813206726ebd2330c4a4aaa6c8c11b07d135363fa890c9a4747243bd4ced8a3615fa675c41d0e5e13fc29d4ce78b3a36fa515c72f0eed23961c6858b013a238607d819c908b211444648a191062022429c8a1121920fe01d91f08fd714b4390463d82561ca418e44878b3a4392122c59d035107761e2833f07e1014e0ee824500aa014c691424583ba35340288d2883bb011402380491d8506ee4708918833f4a6c164885281bb17ec2fe8ffc8147208403b4003833e028c00181dd0be6407406e861b2565037606e8ef7026b067c05181dd0be640740018217044e06ec7d38fd30fba1ab446140dd826a091431e819f014607742f9901d01ba000c05e868d19ce33ac02f81bb0fbe1f7488e86ad03ca079c1c68217044e3e4c7d38fd31bae48640fd82bd04820bdc41f4135826a3a6412281dd0bee17d47ff92cb209d06ee3f5863d0006089c0dd8fd2826b000c09a848690371aac2eb8646826b1fac122863d033e077406e8003026a3644163816500ea1f7c88e81e70bc6187436a86468fd7067c05181dd0be64074001861d026a4b9c6c84245848a000a3f2c05f21090776001845b03b918f600181351b22006c122c2211f29077e30d81fa83bb000c32286430852067c30e80a3026a36447ff801d051a089c1108fd31f2a17dc35585df03761f7c876911d08024a6c0f3850b2446413a0ddc0dd026a3644953807481bb4ad4001c1351b2209147ca8003008e0372001c00314564072001d045026a364430984350006005400e8019002e3ffc74c8dd70376411409a8d91086a23349058f7d00ed06ee1228f950c164114464904f05ca09840f941b983e602c409140fd8fca20c2001c2451f2a000c06ec20f1f4d000e82281351b2210d41228f951d6a1f7400186ad11860372001d045026a364421a82451f2a3ad43ee8ef70d5a3dfc7d384bb0fbe1fac47287e11036482c4668f7d0006037610e8fd2813f017c9348150800709c43568fa724320bcc051805f026a364482284350c2609147ca80bd033e33b467488c9209e3e4c06e86091bae03547c38151035a06e40dd8f550f0e1e340018e9900720b940f9825304be4b92001c3b9032207740ef832701fa18f400184e1210e027a7c3c0a300be00447b64f7f848a41327bec245259e3e5275ac1351b224b3c03a4245a08a028c05e819f0d1a04d46c88ce719d6006c515901d009210d412280611f4e3dbc75a80749edf17ac00d87df0fba4474356914503ce12ec1c6823111493ad6051805f24ca3bda122c1351b224114515901d086a028c75a8dd71ede3e9c122881f104e1ab4905921900ee054c0988f711ded3dbe09a8d91086a084c7e98f6f254601da7b7c5eb1ef93ad60518f93033d38ae023807281bb067c36c80dd206928ae051819f00c601f2122d045026a364400d9145048209142f581e7033e028c05e868d19ce33ac02388a5237a20c2452c615008e12ec0fe82ad077220fe1b0883f04f9215e90588cd23dd1f8e2d587868be7018c8f4444b8fae2292197c6150c75028e51581351b2238ac021844b1ffe0074039920b119a0cbc0518f812089028e11380a2865f028c7bf8fa70c2a089c82240a3945604d46c88e2b0086112c7ff801d00e61f7435687df223a3dfc7d3819f065e028c17981fd03ee173430a8eb48147215c3f185f30296420c0a580a301c2) (q (ReplayFast.packedGroup 6 0x4cc02e8cb3085a08a4669413386d2061c1bb813319a61f245e787e1194a4df44e4843b175e00b40178225180631b46268c9305ce064416389368fc3062c0c680130f922f3c0c6818b225231b4010803100762ebc6018bbf08f243745f28089008631340b0819100de02843f687e099d320848b94bbf8076300c1bd87c906d206340c5912904de31b45e7818706ee2efc3038ce305de0b3449b8969013a265a5dfc18d031644a4636803b18061f245e780cd19860da40c383772716338c17782cd189a064449b4b8f8c0e4e2a3e4c13319a603346618135194a4df40158baf0e0310ec4e442738d5e079209ac037094e46ea099c0cd198644541148cb3175e04d40668cc304522ebc88a8cb3009206245e7821718fe186c86e8be504e6425c099427384e608a45d7427380aa062c0c68bbf085e329442c8227225217f40becc6d18060da41bb8c9305ce059403787df0fba4474356929b2356338c67486f50a521c8a09ad2cd194a035e21789c8819b03345f28cef0f92035c5e78037026a01749be413581ae2f3c3e48037019a2f943808c6d171e05f45d7801b008638ac3f88c7f1f1201cc950827319be04d46694f899f12324c3e480d7179e00dc71587f118fe2ebc0668be500861c04636801b087a4a5c6698c290bfa255c0af8c03027201ba7c4cbaf233610f47c4519b8f92035c5e780371c561fc463f8baf019a2f94021870118da006c5c7817d00e609cc7c4c22719a538ae0668cef17c91fc60c5818d00d2004a3f3c02b01691f2626a856b0afa12c465280cd17ca1c0463680d7179e1f248dd823f00562ebc21c80430bee00a48cd81e4819b1c0463680d7179e13542be856b031a06243e4823f0fe2018c3f380cd194a12c4138828d050e00a42fb91bb19be31fc0158617175e011c9c981e48fe306243f888df851a034a3f8ccb30982337a3f3c0d7179e00dc0c5818d00c6004a3e4c57d030e15ac0c680b9016600dc258470181ae2f3c01a80dd830e063413080b281af03745f287010f92035c63f47018e021fc45d784d50afa15ac04c84b7085210e48908ca48f931c043e4822119a51f263f88baf002e011c03987dd0d5a1f7c876870101ba2f9426a857d0ad6026425b818b031a062430a821b03fa3294894912125b2017c6148549026e04c450347018fe22ebc00b80dd171e05f4636870119a610f42f587c918fe011c7c48f6f00e51f2606e8be501af0a1c06b470198da1f9c6528e2b0bfa1fc45d784d50afa15ac04c84b70ae60ddc2bc842908661f2420a91471966237c0038621151614a43804e2b88b627223f3c7f1175e005c21c925310f2085c3f38e2b18fd1fc606e93a517c9149e30b86bb084710dc29340dd8316063406e8baf098a130c66f8cb30c4e01742118081002503763f891a11926037400b818b030e1f24107821724c631b466987df0bd643b488e81e724a64a6c8b982bb194a338c601803b0a62049a8d0c21301b933be2618cb28fe3131466f40dd898a337c3e49263234203723e4c433087a10e46598cd3194a04d636a924681bb02240218c7f098a337c3f88c29002e498c3ef87dd21da447406384c3196604d48ff8cd30f92036c1138c03192603741108c6c81bb13542be856b013212dc929929b194a037401d928a826b09c400b84d50afa15ac04c84b705e60be417f8c93026a089c669821b194a4eac63692a50d661b0c8e18ceea757110c8905297886610f465985ed19a51fc62628cdf098632cc0fbc06700f904ce94b9262818f1fc435681f7018e04cc3e253a98a96107a952c43d0c2a4a929d3c5e50c71035e0c6818900c2035a9d2c05721b94e8e4f093a193da1e644df539f8b2a0e5c3af539da0fa0f8a9cdc0c512614e6621e85eb1f1121a641c8868a20b01a488253978886108a9cad067128d48de0c58187246d43060e5894681ff430407f537f8902216a935d0df11911166301803108b24dfa5e2c64d24d52efe0c5818d177e44a45e243fda3320ff2512c165058e28929c5c45527152f1600b801d17893b0e2fc8ec30d094e4e35781fa977f006c00b8bbea67700e499d53918c3a1a9a9c7c09d12cd4e263019388a71b1154252938b8a52104296ac5df0d1146ce02492d48d971b2c31291b2a713129403c538785ca049a9c2c60326fd4e0e308863aa703180c22a937f894a10529bec18b031a004a9bdc5db0d114de60c5837106ee06240a4815102e60c6a9bbc6b50c6d4dd6410806e8147028c8ec5373889247a29b8c04502ae01ba9b7c48b08760ffa9b6c3b507c506c609781b0a6d725840e48946917316841d288b88ce702740cd466b8cd619cc2f0536989b2161404e819b11424d729b3c5a30126022c2bf836b03514d962c48ef6a6c7436c0199326a6c307640ed8912a6bf1d240bf85890fe54cee172933aa6bb1614978535b8ce219a42f053598e261c5c2f053578bba17543915355879e05040df5353879e051c0df5351a1d616ea9a7c80f0b794d3605681aaa69706d49a4c80f0b71402649d81cd12a93fa61e483d70f8135ee7f48d7b085e402203cc6cd00f14d1e21c84371b194d167f98d6d087a3fe23fac7470f3a1fd29a1c64f08ed4d061d5876aa67f13fc28b52ff87864bfa97bc5a925ed4c9e2d49326a67b043417652f9870e4be299dc60903e54cae2d4932aa673043c91a53138746) (ReplayFast.packedGroup 6 0x2c49f950a387ae02f4851541982761412850c18b05624282a0bc595072e505c0cc53f781964fda9a6c1172699505e8659092a82b20e44045413a81e4c4aa08d1d1000e473aa07d08301164f6aa06c5af212109e61d99133046209e4431540b8702420ca04c09127b5501e38e82eaa80b041c08b8012a80742cc1f254018b3e4f229ffd07d07c94ff620284b4a3ab0e8c8ea53fb88ea4f6a883d10700c2428a949c5d5252507e635681f8a7f30dd41b382e8a7ef032400950ad838642b40a6417d82fa4aa29fac2b10025210e8b283bf10854fce2d381aaa77f1cdc9df4d918b4e0e8c6c888af07d222b434593f1820e004a9f6c3d50e9e1cdc39a93eca7df0fa49f481a8a7db382c1c053eb806a479a9f4c033016d4f9e0d483e90066473a9f2d0b307cd4f8e1598380a7c317642ea873ea75b4eb417753df870208dc2f053dda73a459a9edc1c321064f6602f80d0a7af41f41ef53d5806e10629e9c011029912a62d38f49095206a29e8c6fb0bc14f3e27c8f48a79b12a427c53cb80ae12aa9e4c40509614f1e3ce8b80a78b16bc1eb878aa787046c0d553c18d4a17829dfc7350bc14df62d1937ca16b0ec485a53bd8fb60f8a9ddc6a325814ee63ed83e4a76f0f3c1c053b590724be29d9c3a31b214ec609b81b2a75f0e8408d80b103554c2e32f930aa75b0dd413753a785b209ba9c6c3a307d104e60288138a10b0f0484241b9806606e28a5c749229546762d2919ca7071e549c652998f2a4a629b8c615274d4d9e0c39366a6d30e4c9b451fd8bee47f284ac05121291a2e004868aa56b0f0495a53658bce4e0a659c5f519654d7626c935ca4ef075c9b2525380324dc2897c3a9225d3bde1c78ef6a1af0e8486b522d808e49da010c02124a5036607380d8915300dc91640df8306037a3a5c74b11511bce3a586f28f9b060c3e6523d82b248f2339c3930ce528ae1de8a2aa1bb0e5c86e52c780524b1a0efc05503bd4b962c692e4a62b0e7c98a52a9804e4aa26c8c5a31b21255e01d8956a7570f248b8517ba16245ea457c187115d22b60c488aca74b0e740d3426d8c0a09b237cc2db0df138263038e08a61b0e7c98653418b524d02784c45f1e1147ae01e91eaa72716bc05d91292122189439f519d8e9a129424b919d21dd4e36967914920c94e2e2c284e70b7519ce2c98672a70f164c6328672a533138494c538583524d8c05b537d87d206a404590fea5a32404952c7db22654a5e1e18776a1ab0e5c2ca880520fe066486a9092a51b163407b839703314a2e1d281150e320baa92bc1ff23bd49362d583d10f0d48de3cc85b8a41b0e9c94651ff8f5a455a8cdc7a109c2466a8aad1550365470e1d181a6a377022400f80fea34304bc0d9519b83b616f28bec5b922921dda894c5af07ae1e1a87cc46b0b161582871c141079e0c6286ec595033542962ee919ea12f19fc8a94f8987aa1a843c244ab87ae495a136c03504da07ca24ec49d095615fa7b1c01b0bd623e237cc0e30df112ee02384ba9cc743b488e8e629c1300ec7044e2b805217dc2004cef80b203840b5814c99c704bc0988ac099bf189c3534cd38b921ee2661c1c903a2250a659c2cd03cd3296301938c99270aec3904c7f843a0baa631cc6303f531b617c8eba980717dc6014c4d8bee00a46264c038052300a626d2a9059a43ea614c0290bee0792601c3ff21c607925f2cbaf02ca48344134bcf83b2074c4f84bbf839a27d25d7c5f72499215e42b891b01ee24da42bc0fb01f2244a3f8c5e907fd1f4622093848a63110429846298f3643e43af4531894a4482288c3ef0f75037636780dc84b300ec91b417d8fa2144206ec62905121caa066d17d1225031e31286aa802b033466180c70a620374659804902fa329400a8c6d0052031c2148073002a31b406380cd1986118466980dd196605f465285f70852215a06ec0c7019a11246614015818e0334661825902fa329406380cd1986118466985e90852184c48880c701ba00bc5d78049002a1f26214807281bb033466180c701ba118466940dd818e033466180dd0a63118c5d740dd818e033466180dd04b3112465940dd8c2605f465285e9018e10a406e92d10c262f94024817d194a0074063842904b21f7403942598092062435690dd01a6018413881fb18fd037606e8bce82fb03346618455018d04ce2989386818f03346618133000e1f2465289c9018e2f94031805700be32cc5d78c29086a334c96685fd10b248ec5e784171806338c11080170a16036c0ab8c6d026b17d41668258818f1fc463f89c90f9232940998041019a330c0638c2900b2019c5d78cb3086a334c96685fd10b22f3c00b8221044e05f2063c7c9194a04cc00380cd1986031c09a8baf0036005c6368bcf0c163d8a09ac133018e1f246528007019a330c09a8bcf00f6007c5df40c7825602f43f88c7f0f9232940998041019a330c09a8bcf011231340d78cef00f62ebc0358c930fba031c13b8cdf0c4e1b649d484fa99df033466187c9194a04d45e78187031224c40c88c030266001c91b4c938f9232940998041000e01bc9b88153177f48dc60147f1939204cc034805b19662ebc21a821719a51f264e48133000e033466187c9175e10ec217801d19a632cc31087f100ce31fc614822118da1ba4113908f1926338c0af82f9033d1f8630c90a48f93))))) (q (q (q (ReplayFast.packedGroup 6 0x55f62ee8508a01340240ec81d312612d662c3858516b14fd69fa8380aaf721842dd5579a13a0f9aabbc5dd0baa1c72abac3b52ae716ec40781b4aae34bd44b14b778b0e16142c18b76aadf55bc0e881db12a955be48a81d3123d55b61da934aa94f0bac37a9407a94e501aab5c387071625e29e9c00d27a54f7609b81b6a16719cc85994b09533073c9ee4a4b9532072452552efa6824bbc97b55698b42458c3b55567a56a43249855565a1921d7aab1c2ad06c155860a18209063d557e2d48128aabb1a9439f555b8c121c7a5f2c01d17c9556602f8148aaaf039c1c054bb875652ea189c0ab0216068a073c31301cd5556894839d28e20f5c2d781c3061e47e405d81870e9e039c1c082a1052152fe00494beaaa7002400380cea7a34f442bf40e781ce4702470c38f0b1e2382aa8c0bd26a9553e20e8ebaaa93169c0859548a7fb04f49fe486d90da28aaaa6c137238d4c161a19304a7e70e9c9f954c5877a53123adc38d04820b2415e875aaa970e141695549815a0692aa3c269055155161c5875e83cb17d40f25543a9d2517aaa0c62b231154fe44d853ca7f715bc9fd436184620e341b0553d88c64a7a0dec5dd037954ee0048011024950a6993936302493d8697b934107561d340c383c928e2436c993833d0df20a6c1508f60a4af0f340ff83c324ae50a418d5539878a0cf41f842c3906e0d84161824ca12f0ea484b53e5865a4f9477b5537864e4f5aa9ac3a90701438e0ff834121c554ce23980c6aa5b167c25c952d096d54c6303872290970e3c425950ca4d349a4877552f8022003c068552d880a13ea180c329060149a63379268aa57167c2bf849f0a654f761e193dcaa530adc18d42d1855a0b42a16c3b728594716226808486070ef48e28302aa4f546c3bc552589f63d22a91c38920dd3ad6384858d01f23ad23b0c65b0e061d82a90c3912615547ea8690cb25c9546e1cb951aaa3b0cb4a3f8ef6aa37241c48793bda1264ef2425c0fb1095546609891c6aa2f19d43b35513a0f641dca729317017a544aa8ac28d2789544e3468292aa2318842f054ad83fe431292ac05524aa077a403d4ad100d424e1cb9092a7fb0ad492b4655851a0aa2148c2910ca9092e1af82bd0495471e1de872f238e28aa3adc85f12021d6a6a3c7ad284909fe13f8d46a13f13bc9fe5093900a41fc84f82cb2125543e36a80baaa1b0e3c2c780fb0331542e1d883e2aa1300b408f53b187764ec2a83c13b057154161de91faaa0720140cc55018bf61c7a425c84b05a553fe37c8380a9fb0e94a4183f0a9f71e94a1254f9a4c219caa7bc3b723f553d61c3824c98ff31fc17753cba79608b29e0c6a327815136a74944d016d53ce2f581e6a9e30e1c12754efa36a018c02b8466a9db001c09054eb85d600e417454e9801a001c05b54e7874a1c642d0876ea9cb0f0c0da54dfa9be47e2a71c59f097215d429954e1a6aa0a1c87154df851a02eaa6ec429258d536e83e9166a9b308e40538dc2a9af0ec41ef54d584861d6aa69c5df0bb61cfaa68c6010d05533e3c294cd8c5a1cfaa16d42d0ef1532e8f9875a9f0f4c5c1e18f8684a347cc12854c980ae46d2a63c6050d055316397877aa4bf1d4c92f54c38bb61a0a0a3c147028a004a9f1c75127c54f1e9e38b64a9830f5ca0754bf800e0342a41d483268119560488654a97b00249ed54b5a96a2e0aa5dc5a925ee49a432680baa973196c3b454b78b4a454c3369268a69b169c1d1934ca96b2e143c98b64a9671bd4868871ca9630e1c1f251d58e324752a57c813295b20040b454ab8e0603bc99f54a98e5e28ac27f813110a518f61e1907b20ee18f2a53c2e70c120baaa52c881112a123c2af8512a9470e5412791f30ec1512e1e7944aa76f0abc9db548d846252327b0cf61070152860168120a93f169433a876ea82b5054127549d8c0a4362a1bc111286d526e1db879307c95266118824aa92f00dc8f3549587961eb498d549389064b1a13ec3c10d2a09f2a48c59f0961523e315873aa91b1a5c421548b8c5a1ceaa44c7d91219521e93d8380a90b0e643d683f0a8c31874a30548385c24c9aa40c09327b551fe85983e2a8fb13fc8aa54778b1e51daa3dc5a9264e0b843b754798b1e0e24a3bc0f7033151d613082e6a8e7050c9745269a25249a405d547187920fc2a14c729025650a2a37c56f014a025aa36c397213d509e1e19427262d51ae2168d6ea8d30abc18c53cb80b24f2aa33c1c300be420aa32c3a1022e02ac0d15463a3a606faa30c61f0f15517e0158084a75f168c9d7545d920e28aaa2dc61f0e75516602b91d2a8af14242bf5455878628ac09b942685b30b641c05453874207c408b82e6a8a301640a6544f87960fc2a26c00b0299502e2d7940aa897051c953544985560bba9e1c5a32785511e2c884890ebd51161d8832b07c54f1e9e38b82a20f16bc1eb9106a8870ac407082e6a8830e2c3ae543fa39a3172a1ec797170150ee08a82eca873196c127428f879a06240a090e307020a3c255543783da0bb2a1ac36f04dd50ce33a9152a8631a3439493c4a85f05cc0e1542da77a243aa15c3f5092150a694b9427a0f206ca31ed2970c7a06ca2b2c5650aea12e2a12c6a10175508e62d8c5d1f1950862458faea83f432c86e52b38ac64acaa0ec5812131506e3a98237070120ce09f8832a7e7) (ReplayFast.packedGroup 6 0x239c60e8c8305fa1b5c5a88c8891cf58ecb1e8611008e499c82b86ad085210f421d8435118a18dc2f188e7057623a40af8c2d0db23092473c7530ea2239c8f585e10c4e32a2b1dd63d185e58fc2f28c2b2c763202b1fc6110c6e2314356963f24ce5904641563fac7e011c475563f983a0bf45a6563d8d6658f460e8c830a7258fab20c4352c7f337c63c563d8d6630bc308804723561ab4462963b185a30ac915843519be308a617c7530e9a30bab1dc047235620c4905815f00ee057c02391ab1062482c8888429086a239c66f8ca920a2589c2948c09247a33ca66fc7530e9e337a473cc9f20a2142c295852911cd03f6110821f175a2e8c5cd80fd2c76587c5d986270a722ea2b1dd2170d5a23140288615043e415c31b84290bd2179c5d38bb52c6314a4828561f8ea61d3435986b5176230be13194c681fb485c35688c50c2a087c3a987510e9e586c5d385e90c6e1acc2f0860517621ad43538bb280a708841bc83730632087c3a8874f00a603f4a478bb881fb1d443a780fd291e321a07ec04701fa18ac66d8c310182057c418920b222232ac03b842920a214ac2948c2ea22310ec88840fd808e1d4c3a8874f2c3617842f180fd2c3e1d0c6368c30ac3f1d443a7961e81fb1d443a780fd2c3f1d0c66d40fd8ea21d3c21d963a80a708841bc83730632087c3a8874f01fa586c02987432c611cee21a843b193d014e02987510e9e587c39d8bb8ac3f58fcb1e961eac7f1d443a7873b186158f60af963d11860304658563d8ea21d3c418920b00ea0074b1dc7431955587e3a8874f2c3d03f61bc837306321d3c07e873d190d03f610f82212c76189466d8bb9186232ec21a80c102be03f2b1dc22106f20dcc18c96210c612fce0b2852b17e558e6828852b180158de2959050a6ef17949bb56358f2641aab19ccad085e2eea5a8c74d0e9e2d1c5a7879316a158c65dc8cbb085e32aab17c2fb05fe307ab16cc1f191a14e464d562b85f230c2a2dc7510e9e516ab14c52d0e3930be608923d19f9239e4738c1d0a7231e2473c2fb2c5230bc5f98c230bce0b2c37888e7243158a629c8cb9247a2ff2b13c60b12ad430686089be92bb40244ae89bb0396250a56dcbbf1497292c56d5625969a0cac5b45623ac4610c421b8c9eac4732bc2168ca0ac431d3c39e561f8e76321ab0ec5d50e711ac631286b0ac371d4c3a8860b0bc15866309861518f1585e6588ca3085e2eb2af8c39f2be158563cc92e68c53139c32f8628ac27584c4f3866513a1584e331866113a958462f4842d23dd583e1ce81a29d7f167c75f853298c71854631560d81ee201ca3b560b8d2a452ab04c3b522bd5236062948cac0f0e543308628ac0b161c3cd9572ab130f34ac456038b5a0f240e141e98bee07a2b00c2f3243157fe35788c2a807015c0425061a0c20764a01506b876e41aca4d557baaf64b9a201c7950b76452494b41e983d2100aafec071207e0b247e554ed801e53b2afdc3992b860fc2afcc19721d616daafbc39f0ed157d62c1933f18d216da8bdc3850cc245eaaf9c12d07764d22af8c7b50ed54eb61d081eb275957bea369261036554661569518a10f0abc19d9086abdb0f4c2d791f9038604ec9fb46c58d8a236445b55eb8b12251aaf4c6750f4a1d9aaf3c39f0f6650caaf2c3d50f09578e310841ea58319b496055e18cf61c543b755df818a3ff28e4c7490462472495a52eba5ca1c2497555dd871e0662a1ec79928791a2e0c3868aab9b073cae653dd87764f729fec34127f950de1a39436abb70e74a385419820a50629ddc23b27753d561e08f54996700946595277871e49daaecc01b00e120ae02a882aa61f166c9874f7180be3dc23fac38b0fe9348e1de8d228c53161c3144b17877a2c5aa3fc38928fd499693285b8abaf0ba496582e6abab0e543ae55d38726066aae8c363063951fea3f819aab5b17f4ad655cf8a520baa865d0cb25e957361da91a0ab9701948ee55c9a5ea25b2059c00d000e02caae3c62f0bc14f5625793d4ab07560c20955c5874a1dbaabdd57b1219499693288b2ab870db41b182e8ab83456c1f355bf8022002c05b55bd856646e2addc48b1b6556e60728120ab6f16a43b755b5876e452aad9d23d1ca54f0e1d193c2998716c466153b783124edaad8c67729cd56bea0283e8ab5b00dc20b55ab8712066aa4dc38b2935437e90790df0fe156a62c28583139955c6ab8894cab4f448420887cb0c0e0bb2ad2c5a921b6022c9c255a38bf617fc17444e389c62722ad0c5fd082d51ee1d2947aab3f161c2c18b60951b16242c285831519560e01e95829987330c48a959d83ae24c2661ccc3039a244a9c3c393270d515e2d284b085630ac4a2b52d58bb24b52a2bc3790566515aacdc94d126219cc4ac44e389c6274aaccc2af07a20c629bdc5d526f51c6e38d82e899db161c2c48585152114962928cecab2f26d40ec893cab2b4f141eb90b903854f7e1d093de952f161c2c48583152d5086a108fc2ab272d5c5e7caff0ce62a125dfcbcf177e2f3c50081d714b12f3e0ed8bce977f07445df55918c0610429eac60327a9563e1e887352a5156361c48387071629aaac5c80f03654d269a481b2ab134efc3c54dd98e9e0abc6ec558782d6070a9b0d3611276075c48f55858c0e1c72ac1c3a1006e00ec9d6558186ea0d9c177557f884a)) (q (ReplayFast.packedGroup 6 0x4442354c7530af60dfc2b885691956550464f45318a621aa421a860b0c0a014c3a8874d1056236c387885519091c3eb0d8625190e1834305803d0af615a43a785e711921bc446391b70e1e1064828845518f6130c5ee828d00be474c06a86cf096d1c3e285852b0e1e0b2c5fc48db8c16320c4748c850bce130463d845525a641445e0852b002e4b745fc482b8d5214c4b0d860b0c0a014c3a8874d11b6189442a961b0c1a0dac1bc882b18fe47ac151826304c22cf459f8b5102a6130451d4b51886a012403a890524162334464869726e2339259fc01700322ef259eccf325c2302251dc435099628ec46488c5119a3dc49058bd702ca01da51dccc9181e339422a81650d6a28ea415c4352c361834070816f0a56414422a8b3d198e332426585e717c2017c4154b3d886a2cf446288c9098233ca59ec6ad2432130c17984c1029a017c5f548db8a621aa421a80490836586c30686330c0a014c1b5874f06f218c446d8b3d19fa232446286ad03f609c489f80d519960a8c26191eb17da0bac0b78f70967b182c474c7510e9a215246dc43500921d3c47590570bca179c3598c2f01aa339414a91eb26760aec602816511d11aa6298860b043e18143a8874d1746215402a961b0c1600f410f836b06f22ed42f386a920a21054285852b172e31fc16591eb0546098c150826127e62ec45c888db24f22ee246dc74d0e9e1ca43128bb32c3e2cf45398b35167e1d5c0c8906a8d530154214845511d62eac5dc84c10c4a2eca099c03d026514c6b0d860b043e18143a9857b06fe15c41b9856906f214c45d18ba92a82189c18d8bb917660becb0f821f06d60de4b138443172e41442948bb518fe0b2c8f582a3165914c6b0d86050e9a14c446d86a918f232d40238263185e4dec37184af195e2f2421e913c8d53236c354860492070bec4d746a98ae2182c2b487530af60dfcaa0836b06f2589c22190510a5231fc8f5826319021aa400148db80a6240c2f286050a62586c3068c79008e236c65d8b51118a1ab40fe82f32c412d46b0d860d0bca236c65d862526ee32da46dd21524cd14c6b0d86b3185e14c463c8cb5008e179435a8cb70c4a32ec475842920a214ac2948bfd11b632e2298d61b0c161d4c2bd837f0ae215a4aa086270a6233dc35a80028a63586c313853119c2320c2f2804711d610a482896270a52302446d8cf28a630fcc35a86bb0a62331422090512c4e14a4354cc0511b63392302c0530c0a322c3548c8d1207019c22184208d531aa41108c908d531814645961b0c1a087c5d28c75008e014c21a86a91206323c31f88c5119a1ab490581fb098609c45ef805f23a648fc5e14903886a1d4c3a6890326e2325413186e3298d240e21a80470e9e231446686ad241607ec138913f192e132c5ef8f7102a601da354c60d0e9e1acc6178c950d6a1b0464b8c8f245623143568f6b03f5181663a821f174a014c3028c8d0c3610bc1108c910d52325c2658bdf1206017c02388c5119a1ab47b6920b2432004488882f302a60532354c5e9043e2e94217861b003a011c3fc874d0e9e1acc6178c950d7e1b0464e8c8f0b921efc14d80d48c0b1d4c3a88605192217fca88460598ea087c5d288cb1936186421d86050c4e325c3548903a41e1acc35a8c2f19291aa621d801d008e476a302c5e90c32087c5d2801d008e1d4c3a8874f0bc2181430481ef192a32645a886f1118e231493a90ed0d5a192c6fd81fb192e323c13886d90d51232e3a8874f0b9f18ac39c4053843e1d441b9874f06f20c641108053174a31d46488c1f0c2a232c64d8bf31856322c2e78c2d291e32322e7c7510e9e483c3598c2f1206173c64a4c2d808e231446686ad2416486409891109857087c5d2822119222fcc3a9857b06fe15c42b4860b2a82323461588c5119a1ab49059219026201da615d61b0c4a325c2b885690ea615ec1bf860b2a82323401e821f174a08846488bf30ea21d346168c99185607acaad4c2d8c2a179c2608639191e1ad49c08c94985747ac1b5874d06f24cec29494a697e710ec21a8c8b191a18acb0d48cb843e014c5d28c75008e307c1108c9106d60de490b88310d5a482c46288cb17e610a421d843519163234b1391eb2b9e41425f9d36519324cec5fd801925892d463a8874d08764d94aad8c98919708840298c9118ea307c90b86ad118a185410f8ba50546098c64a88cb086a323466f9377192d232e2f28c75183e485c35688c50e521854b16863919be173e35a8c968663005c2f2936e81fb122c1ff40538442087c02980fd066231f4613804724ce057c418920b1196328c00e80750852585c47482bb11ce173c7c781f291cf001c21048cb844231f493388312416057c2e791eb057623a242ac5290e39173e1108c7d008e09842e78bcc8663014c1bc83730632239c1988c2f10aa307464082fd0d6a2d3242ac331185e184407e804724ce20c4356920b118a4ddc615815f11d20aec42a9111194d215661791eb04c22f442e7c01700dd0cc630880fd0d660a8c198863f0c6e10a421e843b086a173c2f2853105f6499c41788ab0e661dcc42a8ca10dd632b242ad05123d60aec474815f17e514c663d8c7718f214c46404331918a232c46686ad10aa482c9338c1d008a0bf40af833122220aec8f58c7691cf014c07e837906e60c64b1d82a3054e) (q (ReplayFast.packedGroup 6 0x41dc44d87770eea14ec1ad84c6a6df3d0c9b78f32ab8f161c8ad49c5938a22d21f1c385065a0f8aaddc69b24c956d61c588f0aacb16ac3c1555b91721542aa0c5690ae2172aa88c3d10f1151c6a179470a98f16bca3554918f2a5242a53c337226d52461e0960aa91f3c447ab82771bed51ae3d49156a88f1e4497a541f87864682a0bc0d9070147261e091c8a7af0f2c3c25385a09a17ba9b7c4cb1bdd4d960eb9476a6a310bc8094d61886210f46b053478b1a13fc07c92eaa5e30f3c0e152dd8f3256d2969cd9f090a38ea962d3d72b994adeb1482e6a5633fcc809842f1b0932060eb8c8124ed4aaeab293169b6f12142418db6a5530ed4a585279a68248ae2969326a4473c94add8f408d8b1b142de5217a68e4d12354c6a92c2d48269a88672a3270ed41c483e4a2b70e2c8b550578b12415a8a4d5cd20fa4db289fc5890712582289ec5870716582288bc4351ac543560e9880f2b99432e0e99608a163456c1f1508989b216ea82bc1d720ad421e4079164a0d719d497b50578b6e43ac93b480f901e16da827c33707e105a607a81689f1f459423580c509b23ff27bbc6e909f533ce2d483ab25ee50cc6794f71875219dc3b44f6b8752413a75dc3b307bd33ce33b938499c35434911851699bf08c4421c0c51085334e26d92f0997313e47a04cb78f6619dc98e4cb58f6622e20d5c3ab0355327e1cc8c9e995f0e941754ca987164aaa653c39121624b92650cff30916374a64fc2af066e0baa64bc38b288932561578337078a0c62641c4d91175320687585bc98ff0f049324c2f83b645aa615c6d9017530263329368980b0f2c98d4bfd83ae03dcafc4bf98eee2fce8a485b497db47e48d280ba91c7158c1f44825904a238c38641e9805207a25f5c17901092f8e357929a97bf10eca354bdd855e0e8495b4bd7a19619ca5e4c3d303852f0e1cc82af066e43525e0c4891e512ef61cb880520fe511c86e4ba98e0603bca0b4b97a83e4e7a5c9c57529211d2e21d85e90e952e4621e85e9003a0ffc8cc8b50971b17542ed868496a3010c21e8072967f1ab409881fc967b17ac31c4a4b8e32421a2f7c3950cc2161c3af40fd8bde03f251dc5ab09f5250e2cd95f0924f1afc95848eb898a2f8a474c6270bc114463a6874f0dd6144246dc04718c5227e463961081fb008c07e482b89fe482499f47cf85e633ba263c4c710b51d2e46388cd21da482c00e912d08020ffc27f846b0b16227a3a2c0490032059403a470f8dd61c3a39dc01d00e51c963a6874f0f711c3e3a6874f19a51b962e4874d0e9e1b943dc46a98e762ea42168ba68d33330c5254689a6c2249c4dd81d51285199e8c98bab086a32ba302ccb1194610ac66045cf80d24dca298c64b0d6a199a280c7530e9e189c36c86a6880301140af9110866300746fd42f58ea61d44ae34001841e00020e2c7510e9e061631687388003087400040df8ea21d3ca4740778bd210ec89640538876328200bc80d032d000600080df0ea21d3c39c400180ee00041108c7d008e1814029874f0c1a175406f862b0c4a1cf417981fd1062482c0c28bcd002e087c039806f0852585c0b29638830b335c658803504c207cc0c284cb17c50616130803506d615a402f808b2b5e479a06fc001044231f4302837306f20c6c4818cda810f42245a940778002087c1108bac80031814029821f0a6201dc5d18ba70c2a17a40438ba901be00040268b93030a0cbc31b84292c3e17cc5d941858c2a231c8768067043e109c3138bb32c3e061488b8baa830b087c2119177172211e40c1c03504c2473a06fc21f010e2ea430a87510e9e037c46286ad235607f45dc82f3291d037e10f80871752019c2f4861511962ee447586370852587c8f48bb2810f087cb0885e9085a01544758bb90c2a2e3409587450e9e231c46288cd21da1ab40fd81fd04e20bcc17a81c51766132c2638699172649d402f91d31eda14045c8808700461f3c20083ff0b1643e445380df25521d2a03bc5310c0a014c09587450662012421a8077003a17a4b0888f9118e2314466816721da1ab489683ff0b1613fc2358183114e1f5429f92671871060e0c181850f9d01de21a861300ee1a2431f4077886a23349058c3f02ce01da198c5310c0a014c1988c77193e011c2e792670d5a2314354843d222e3282354c61520ae1a2691586b3185e329a2e7cc9f0ea21d3c65586a90c5642e42f1874308523dda198c60500a617a421d83310d12173c87688c70c760cbcb0c914d190d173e029860506621a2421d85e90e1e482c466832f0b9d1c3e029860506621a2421d87250e1e20ac64292a917f120ae21d85e90ea21d3c0238ebb22220bcc0b2948f17f91c962f4843b00a61814198868901c2173c0238ebb22220bcc0a9816711a6310a2e7c7510e9e31e42e78c868d1310ec2f4837306f21ca4308831b0c76231c46290ed0d5a499c63c8c8500ce4aa45fc860981c205bc0a64331887617a400e87530ea21d34304882b0c2218ec46388c5119a43b4356920b225a0ffc933850b08f21c940f681eb05ca1a245fc8c8102ca0cc403a8bc10086473c5ee482b8c1210ec2f487530af61d441bf85710ad21d3441585e12a82183431d88c7119a43b4905912d0e1e142c1728724905710ec2f487510e9a31e419788c721da44b4285871c8e1f321c608804702ca) (ReplayFast.packedGroup 6 0x207c356945118fa0dcc1bc82f30636486485c8cb08af70004635851119220dac1b98379184e15ec15d82e905ce4b2c65182150bee00a418c8c7d00a2079c40f86ad2356230c66d80df196115ee21f800118d61444648857b05920b1c66c8c01005a0214016800f0ff915ee21f8511042a309c648837306f20c6463e82f914460574625443f82e20814387857106e6070c21f86e10dae15ec66b88eb198115ee66a8cc1000231ac2bd856900ae0a8c14e91d1179a12dc3a1443f8a220814387857106e6070c4e48a8b1946309c660800118d632441b5856906f205d490d82e718020fa466c8025058e10fc658800118d6085463e95ff253510fe613806d19220dcc3a6874f06f2106c8d7843f19b60c7443d887d05fa41dc83f8ab716662cb45988a71262e1adc9cf4a8b984e00046358c9106d60dcc1bc83f30c0a46bc0ba8cdb063a0b9c60082fd058e2642465c04724011b4e4af8945039224a2288c2050a221b4a42ac277009a318a369c6d313911d0e244824912e11b4e113821300020dac1bc86d318d6330463e822518961ac45d688cb0872006c66d8ca30fc21fac6138cd902e64ae460082ef02c20b3448d405380a610f421b8ba680a7014c5d546d384261b4c63d843d044a2e8a369c20507de1d0c000857106e61d343a786150da601c466385eb0f761acc3708637198a231c462911d0d5a47645e582250cce2eac9168047003612ec5f081fd03ce09c403191d105e60aeca17834a8da7089c36988cb044a1ac2369c43d0da608945dc46d3886e10f436987eb044a2e9a3f5c7510e9a181c42a46d3840a1d3c1f7874d0f761b843a186d3044a2ed4378861517662ec4325907326ed1d0e1f786d71a491b4e00085eb0bce31ba302d6230c091ac63338cc1175a10cc658450198fa31e42188c7a8643079c2858c92840b08143698cdc840b081465f87eb177610d40008c730bd647bc21a8049000231cc00d91da840b1d4c3a88743040a337431086b0840b1d0c10289c90642334421e8bbb00ba00c45f543218e86000463985eb06423064545911d118e208c46888cb1a06140467c8b49094e2ce45ea4b498c22000463985eb0ea61d3431b93770d662f646784b39800231cc2f58479094a33c412485308643000463985eb0e8615ec2b489570a56180c3e58cf108f20c845ea84b70492476441188d10a62140467c43218e8614ac3e589570baa27242538cd1087a0c82545c00118e600943a8874d03ce32cc15d91e319fd1d0e3a189c88fd708941024743995a08143698cdd087608945dd46d3844e0812358c5fd0bc10c861908bba840b3274af88bbb040a1ac466e87eb0e8600043698c728fd7340c3588cdd040a57c45dd8c9d000231cc5458cbf0fd600041164a8b8bd6006c21a8f6323de2d2419492048fd71fac3588cdd040a57c45dd8c9d0c5e0bd48548607186a32b417e843b16911fae3588cdd040a32740008c732be22eec1b5837919fe0ba41648b39165e10d417e822d197e582c61a46b1840a1ac4a2d8d028d633274a8082052be200043a9875106d60de495b82e916722cbc17d82fd191230d431190a90bc232fc2fe9632840b57c45dd820519ba1ac43f58cbf05ea00046398c9d00360bcc545819f19fe181c3808cac95171ac43f58cbf0c5e57c45dd8c9d02be42a461a42058d621fac65f862f040a0dcc1bc8a8b21520c723f5c6b10fd6085c66e47eb800231ccaf88bbb193a1b4e7b1816718b91ac61798c9d000231ccaf88bbb00360dcc3a7837919120c6c18c90b90fd5081664e800118e657c45dd801b06e61d3c1bc86b105e61b4c1028c890632019c3f5ccbf243220b488e929b19fe1fbc3f594f319b9081610286b097df10d44e446d386e60de418d806506391ac6358806900ca32fc61a86d30a72340a369c7510e9e522a358c6d31a061ac43a1c0df197d1ac63698d03191232743a9874f0c361d0c41881df248a09c461a805f17de09dc3588cf88e87322430d86d31a0632740008c732be22eec00d87510e9e447c9c88cff2536207c35681df248a30d402f8bef0e8609dc3128cf8a7231d343a794b32476516c2858cad00ee3372369c0012be21d4c3a7962700be019c5f78cbf0996130c67c8cd1045a1b4c9c85627993a000463995f11776006c6448041235620c49058c352c3f057c037561b8ea20dcc3a783790636586630f8738a56f00043a8836b0e9a0de495b5501800231cc3a8874d05760b24a808cfea56f17ec95b9500ac2f0bec59747eb800231cc3a682bb05920b1c67f87eb1831582e31790a8abe3582c1148cdd042a3224af88c9d000231cc1b98379253e30648b9881f0d5a030461a81712232002c0188cad085a32fc8d7831b0299582e1148cdd042a3224af88c9d000231cc1b58379001e001c03d805d00b232fc61a842d118632b4416923b223a0ba48b98c192c1314ac09255f1abe258241148cdcac1332740008c730bd6185431d88c7118a447435691730182306461a95f9805a01640b58084abe30854644514988722722726c32d2291065e07b81968f031e0439c4d3386ea0d9c1734d258e9a1d3c3dd43fd87fa3a7c69981571c990ff671c8d1102aa3492039c01d07fa01ca901c00b240554a637a9528ab9f563c9e050799eaa41e48b245378a6e216a3bbc3cf02820cec95f44c78e9213fc2c185b51166)))) (q (q (ReplayFast.packedGroup 6 0x4f4ca26428f8e9e0a3a66cd5912b05335e1d195ae85630ddc1584cd583a655d2668c1d32ad9332e0ea93e484970d3c1254cc98f264b42663c5af2b2933161d4926899830e7c1e58cbb8f522eeca3544a9875612a497b488d8f4a50ca422c10f27e515661d9855909a221144468351277132c685885b896672ccc4594b318f4e2cc2655c74d2a69328e1ea8380993b0ed4a9b93b099370c9c156954a99330e248304c93876e1e648af4c918b561e22647c519233d323614982a89917138489f4c898d26136c80e4c878f2228aa642c3a105cd31f61c493fe91ef08c434b88f710dd2a6627f8a98983b0ce460e4ba985d22ea41734c7b8e5e58d263cc5ab26650f8e1f183571d6931de2d295e898eb1e9c9a041ab8b5206aa638c78f256931be34d80c5260131ae0e6950c89df13bc9e44c698ef21adc2dd4c63886e18d2630c1631a19317e47e890110721f6ca78835907c1312e09591c686031cbc18043e3a5ca42741f14c47988e312c73f84391ce5312e21784331ce9311e68a8d130856345a621c18108d64b0a61fc38f03aa547261dc7c121dd30e61b1831886030ab418046598cd230e43c485630ade43bc1b3865898730d8c1b790ef0ace196261bd3bf2285309626d90ae98471a843c54c1f89ba13844e34c1d83fe44da4b8d61312e225d432f8978983313844944a498b6213845248a3c980313644ac40b5801a001c05a4bff900e51b25fdc3c90b5a519cb0193ab03121d341cf930d0f6a0fc4184941697ef4e740d94beb855e0cec1754be18e8e16343f94bd987a645c2269c41d09a508ee11d92c097ab04bc9a44bcd87a62e825e5d07d22c92eee4758786975b0e742ce8245175a0fa25dad08328ce4df25d9c749097a13043f989070ee92ec6a28800b22312eb6b018a2327552eae1c592a307c92e9e3cc83e2956f1e6455b4ba598d2145a5d1c5ab0f5e0f2c3c34ba18b5a45c43f281c2973f52bc0d94b498f4e2ce61d2876a966741ec8b24b318b56166c3c388eb0f112cb6aef9164956f0edc8be4a998b1e03ec6704273825e51f2135c01b008e09cc0fe425b84b609ac1c04a8b8c3e1bf42f04a718086059c0374a258b560352511c08b00661f924c8d08306c606a2488c057253d240e2cd85ad07560fa4122936322e2070c04587e491d718948ac90ee88a7009431c910d118e03e422948e980c6108243ec64d11d121462c185b88fd751b48dd90dc8e1f073c72646b1881202b425946a989fe14f2333d58b0b6d18fe39f8dd90e71181632791ac8a2310e4a494045808a587a280c615008e17ac00d850103fa144403a8329240a0cba288c5eb1221140630a85eb1f210de613491ce85eb011c7b788ca859705bc22182058a56154a06fc6c30c7d014e102851105ea21f44e486b10e1e140495d850106e60de418c80df00a61fac1658ccb086e32aa165c7eb05960dcc1bc83190e9a58bc3338437191e18146124667ac5e1fac1b9837906321d346458c210c0b01440ae8851145e240c15d85470e410b2e63d843718ed014e280837306f20c6406f805318ea321c63d8c1d087a0bf45d1805d0595014e280837306f20c6406f86330c0a014c02e82cb2c5e58ac64d42cb80020de41b582e906e60c644c8929f05951816000837906d60ba41b9831901be1814333962f13220b2c01d852b024a003c94f822c8ccf00041bc836b05d2326c618866705f2057451146058002181411646678002326c63882c919f91816000837906d60ba40ba82cb13391406000837906d6199c319860524360ba4018850106e6446418c962111d605d435482cb08622cbc6468cbb05fa308a475c00106f20dac33386330c0a486c17485530a561aa41658431144e32340ae8c228d63272443e82f50a220814000836b06e60de43878c39186e30ec4758c47087a10dc5cf8c3f243646bc17486b10636585c62c49038e9a1d3c3dc82a7239921f6102887d05e923ae6218431188d21f6910870f042a199c4e4487b89fe1f862c692ea8ea700c4209474391ea41dc7aa471f81c205ac0168e628dcb0c9ca8546a99992323c612923d17fd0bd617a82290d511ac661d82c918a11aa617a85110d5200045d08ba506d60de495b821705d22ed45d1961b0592516cb0b8bb88d530bd410286e70a221d4c3a682170dca3494b0d92b70542516c19086a91932321467e8ce505f626b44d8866112d51aa6b0d92b70d5200041bc836b05d21c7c3588c9a8e3f006c000837906d64adc17486b118ea323c61d87e1183e17b464686db88662722358c2c913391aa60008c6118be240c638457ba536012421fc16726e90b361958a98859700041668c6118de0b2c5fb42cda3220b241668bfa864317e436d868285eb00042888205087e08b44e48bad06421ac417a8ca308721c3c66042f585ea3244613815f008a0004635801b0c0e33649ba929a8643582c0008c6b175a006c648874d19620124358857b02a601d43ef90ed223a4a6c66c86a9194617dc190912c8d5300043a8836b0e9a0de4965860705ce1c7a2bdc6b1175a1aa42bd46b18e1e1ac2354c00106d60de43a186a925960ba43fec03b2c111aa60008c6b19220dac1bc82e70d511d0e0008c6b19220daca2180e10d532894600457b8d522722010c021233248fa21fc511087e15ec10a800118d632448bf800b005a00c46008ca3175e) (q (ReplayFast.packedGroup 6 0x382499d9069026503760238429247d028e0518f3b00d204e47ab820f1e1611547a391b30d820374001413981463cec03484552321028e2218069808600ec9658f5b0bce028c09c816b1a86091c785801b253644744638263255a000c7318f57059647bc79d806923d10b2e21a843d1e76173c7a342638a56010a123d637008505ae10a813980864b2c7ad80a30bce3c4429590511e16091c63685011d5e350c0b58138848f010c29590511e163c4405192cb1eb6091c6a1843500363cec94d82cb103e3abc35680c0848f3c44021852b014605d409c8eaf018220b488e8246827300ec07080590272004a123c04302ea14ac8288f0b00764ab400187cb23b236ec04284a708ad028e78f80a303f7087478540a39e3e028c17a413980761f2c345916e81473c7c1128d43008e18541238043007605dc29587cb255a000c0fd8139094e03846dd8eaf23b2028c59f881e848f010c62a8c59044a350c21e8f4702ee14ac09c87cb01ca125c251854e83f7350c02386150036010c9658f5b0bce3d1c36087f8827300ec29587fd0f96048416e84a7094606a2021c1391e76091c4138eaf114a07ec78f80431e9e396c1318f5b25be48f42988d4284c7091c09c8f3b03f63c7c0218f4f1cb6486c2948d4320a210d43a28ce91e15091e09c8f3b048e07ec78f80431e9e396c214845d08aa350c7a3801902ca1d143ef920b223a23348b988c901be3c2c2608f5b1ebe3d5c29486d711f2179400182632451209e41388a580863d3c2f585e71e1658c47ad482783f63c7c0218f4f1cb604e479d92df1a8600c488c413983f63c7c0218f4f1cb6110c09c8f0b041e414478885291eb648f43e8d2bb1d5d04e622181fb1e3e010c7a78e5b0272350c018921b1eb64464757923d0a6308547884139848e07ec78f80431e9e441478881390a01091e0218f4f0c26185479d91051e2107ee0218f4f08820bd472d821d1e161f441128d43008e091c0048007006e36ec2988f5b1966207c41386ad241607ec931827101a237da298c247006e36ec10e8f0b0fa208946a18047247e14a40218f4f0bd6396c01287df24164474466914523b214c431c823f00063d1c35986c324523d7a123c21d1e16010c7a787d1044a350c0238c5318ae091c6dd88a51eb6181c29484170886115479d8f470982130c67c923e914b010c7a785eb114a396a123c21d1e16010c7a787d10bd6396c1238f5b114b448c659424780863d3c30385290832105c25384431e8e3cec12384c31bed1f4610e8f0b02721f3e1128d42827310a40218f4f03ea011c21a843d1e763d1c09c8009000e00dc9b98dbb0a62207c35681fb04e20344a4745319cb632cc8ec8f5b194a000a09cc7d1000604e411f82491b764b2425385d529d2109209cc7d10006010c7a78e5b004a07d48a2881f10461ab446881fb245e3d5ca478531027211e42e6c5d50829115e02e8f4708623cea220c61505eb084c78841e3a4423c4209cc44105e104d630986368087010c037c2291a85010e72d813503c63d1c6fb80190086089c10b8f1f1e22229403781391d5e17b42618f3a83c74b341138dbb1e3e007c1148d43114a088410b8f0b058e3c446fb8043259a36ec03787df0fba447435681e303ce476411f85cd000607ec9c4948e826b0bd409a844485eb0bd4222c2211e150bd617a82171e210bd62228f3b25220bd47a344458bfa315462c82f51e8e1ba496684571b76111400191d9103e1ab40ef827109f603442df80092219111622b9126826b08a46a1801b0bfa001c02f8eaf08b6216491d84171cb63d6c285815701b604d217ac2471e9e08a46a182f5085210cc8898f3a85eb091c7a782291a86089c78f88a50036011c03a87df0fba4474356929b1eb61f3c72d92cb088a3cec7b681df01160bd23e7c2471e9e089c78f82291a86006c02388a500ea1f7c88e82c703ce17342f88905000609c436e92471e7613043e748a582ca216472d42f584e213046dd8f5701462f14001424785ea36ec01b808b1152000c36082471a86229421482252436446448891ad1e3d229602b80370c2a17ac31c88c7118a447435692591e76111c04282251e3e45cc9229198848f0bd46dd808b1152000c36085eb017a314c62b801b087a4dc446d88c7118a09c488e86ad228a079c1238243114a130479d806323a50bd605e8c5318ae46ec6a18047087a4e6417a51bb80ae117401882251e3e486c88c929f235b3d6c757923d1cb5466672d816b1d5d1f3e5e28f568e3f186c02a871f105a1f3c0fe519189823d1a8bfc4c51bed163e6dd8a231cb5145e2c780fb0a2d15862c8846b0ac14566047849b22a144b6993852d18e9447e1d595b6a21b105420b90b18946125c28c857e8a9f15fc2df854ea15b14ac9ea509d8016001c0a65073872a1e74abc875ea0c349dc8758f6ea03b0edca934f91871245aa636c05118d913be2cf84ee84b7000412d4f6f83ae429a358c5a70d611c3e1c2870e832f163c0cb45318bca14c25efc43717bd3d8e19495189cc7183c9bb4e4d8f2a4ad232cc7a50cb1308e1ea8c229b230754a3c4d25878a529a681c79729ed292e1d28a4a99ff1694af0460589421812226c44d242131ce0008c728bdf1e6c2f742c3871a0b0a3adc2490eb533f6a3390ac99f3011c7b74cf1a19e3642672c39f261d33861ea94ce99b7) (ReplayFast.packedGroup 6 0x1bce1cc91a88ddf09fc14946c7a96a1b1c037c79f00dd1b1ea5a86c716d9071e9fb81c68d8f1e445b746c38b4643fc299465d855e32ba31dc79d226518d624b86ef226917de33b87a525ed174633685e08b9f4b9447f886110a1163e36388d5262d0ca61c590b52881090e121832906562cda121ca27064e28da0f1c1e3048515662d681470385153e2cd853121de1d9c1b183a50c0e1d043f14531894a5642293c38707c1109601484248a230ecc8af45018756569222bc65b0f1a4bda229c387192511161e5839f0b4a32ea220c3a7035110d61b690c280eb21ac430886320ee0edc3cb858718d201d2217c1d12be5109671585f721f50146028925c880337043b543ef8ac6070a1bcc69b19bd0cc62d29516865f0f0484542f78a3a154a17ad5c32b0e0bb216ec5970aa50b2e373950e858b0e94391427d898a37e213acbcb2265098e330826284db138434b80c50ab23352131c4e10b0e235a130c23104f909561c28c9c848f0dc42b98788848736dc6d741fba68a485c817843b1b09078e9118db71781060e33088d681fb1e7c89e40df8b0e413497240dd87423762051c5ad18f24f6a03cc3d5192101d62c3879f175501be3cc89ee808716943b7402180423d3c0218f2f00de10ec6a1807900ea3c7c037842900863cbc0108f4f085a3cec0f1843b1a8601749108f11253e396c8b9881f0d5a49143e8407580423d3c0218f2f00de10ec3e7406f80863cbc0108f4f0bd203f46a1801d03063d1c0518f1f00de1f7c90590ed223a46dc46687f10662086c06f8479000636ec7af82690dc21a1c3aa87631eb64a6c4648f0b0ba21c3415d826c80df008402180fd00de060c2338f471e5e350c00e8f4f16a237dc0318075008e43dc78840758042010c07e81831a86028c78f8f2f1e9e1004757801d1e8e2d446fb8075247e05942c740a3808603f47978d43003a03748ed80210086028c7978f811e9d060e0218f2f00423d3c2f481831e76184c87080fd1a86060c79d80431e5e00740108f4f0c2617a46298c5700ee1fc42c5863b0e9611ac78f84ff114e1f5429f8c2d05e9060e224806e82d7238c0e140fd80863cbc0108f4f0bd203f400181831e8e1b04241816b18c600a403c416b80423d3c30a853081fb01bc07e821f1e1605ac7ab82151e2200847a786150d9e010c797806f03f63d6c6268e5b08a23cec261871f1bee0a3446f80d50b5e45b20fdc6cf0c9a010c797802900423d3c30081fb0d863d7c3b190d90d0208fc23c8c0283f7010c79780211e9e17a431a842308f236ec134868482d7010c797821f1e1600847a7860f02d6060c7a384231b7647848bf418388c601ba0b5c0211e9e01bc35d80fd88c63d1a037c24302d63cec12380431e5e01bc6a1801d00423d3c46388cd21da482c3f8847901fa36ec0fd8f471bf62d440018df70be63d5c30786bb00863cbc0108f4f0bd203740c1837922223c2c01984531cb507ee07e81fb1b7503f60108f4f00863cbc0378d43003a231c87687f108f203f410d8003224a3d1a0b5c0431e5e01bc6a180211e9e584446390ed00ee142c0b5424780423d3c0218f2f00de350c1218c5718a61d2c78f424380863cbc0108f4f0bd247bc31d81e31e7507ee0378d4300863cbc0108f4f003a231c87687f108f213dc23c86e30dd60a8c0018b030172199497b8b7283c700847a7861503c505ae02488cd241644440a985528273095405b40dd808e0bd2051c02108823d3a037c53100de01e610f8f0a80df00847a7806f118e01e2037c06f1e7601740218f2f005200847a790ed223a1fc48a28479047e028c06e8003171a109206ec0a300423d3c0218f2f005244748a290ed0fe2198c4e340a380423d3c0218f2f005244748a2823f21da1fc406e8003014619944e540dd8d6600847a7861500863cbc2f486cf0dc63d5c7a3852710aa36ec8f08df6814711e40108f4f00863cbc0018dfb09163d1c6dd86eb25ee02e203cc0431e5e17a4197406f80423d3c0218f2f044a3c7c014861500de20b435690ed118a1fc475b920f08f23d1c35984f680df00847a7921901820bcc757806982e22ec2010c06f0042089c78f4021888a085c788804700863cbc00e8c5318ae17dc0348be51cb6028c3ef87dd21da447435692c71c5630a40f3929b0b1608fc15e82c500423d1c03c92911e76077c90c823105ee13fc235885c80f33d6c2fd823f00863cbc96384791c561ab410b8f110bee314c62b8df701ba01e400180fd048619746dd94e9222a3cec30d81df0f8e09d427f885f0de503767888f57291e4aba010c0431e5e4b1c23c82171e22011c00e80210a2236ec001803324da0de47ab92a11bed028e10b8f11008e010c797873b00d3085c78880431e5e0074214842f08723cec7a386210bda1ba4757908f02be0be40cf8f5a808701a47a7804300dd01a6034804308ba350a021c043014621647a740a381ba028c788413391de048206ec06908aa03740fd8f4702661f7435684bb04e2482c46687df223a037430a80690852006c8a28b3d047e1acc3618f5f07de0aa2099c069085204cc4658f0a8267087406ec0690852010c78f85011e1604cc06e8dbb04c247ac99d8f5b0bce31b47578a230272129c96c93b3017104e66fb8f470986110c79d41338c2a01a421480430fba482c35688cd018223247578f5b01c2))) (q (ReplayFast.packedGroup 6 0x6aa984c98f018a2592980d2dd12c14b261de92c8a5d74b444b052df8d3625fa96ec0c513154b468b2898aa5970f14827479593da1e544f252c9878225fa963c69518fd21ce8e08872a58313844f252bd93d2139c4eb44018e9a4bdc2d48400a18729543ca8a4c9eff361477781571d2110268618ed0810302042048466964f2c9c34d8b88880310047bf52b9949a1e6c52952b7878a37ea957d0ef0ed216849ab52318ac648c2868c5d921a14a8e2c38589153d4a860af8d0e9c0b17547025291a0f622cc853510f8316443a05ac0b528bd4a1e2c385851481068ea3a81a2812f08d404b43ed80020e6c12983eca4ff26fc936c79f13d549a64df92638f42279292ed25d0f421e7c5c3525d96d21e6c5b6525996de1e545b45229a4523d420fdc1fb1b0a3fcc323862126a1495e062957296672ccc83240af874202ba8b7c2eb29d645ba923c5b1183e549291fc4f916f23d2266cc4110c0e336291ec4e1133548ee26e89c8927b137449e499589ba265291cc583152945168a28ae2950f161c2c48a86950316242c18a80a45310b479e52238aea515a615c6eb18552a3e2c48585151d485e4ed950d128d3d6e45a88bd0fb63d6a908c03123e1483ea8f89ea9b870e2428849999b8602a4009485790ae250449280f5133148168b2898099471d3c1198ca2a40313644ea51ff874e0fa28f7c50d223d194e329809308ed090e8f78243168d47ce0638788a3df090c517832d165d1b5e89486d7278947a659b8b6d0e122d7a8f1c7c3279d47862c289d2a3b70a644f251d3a0f2262a8e8c4d91399473626c89d2a38f267497289daa38b276c4f58709133946ee21589c8a36f0dd49d34323855e0c8a6e1cdc30025445e2c3858313b92e9e1db8ba6905319fc7bd882904dd3f76a0d868085b3000416c4d7b9af62f7c88b8fdc962f0edc1e08b16838f0f4c0e34dc3a362370a372c3850dc946b615a8caaa33301748e25191a682447c33b87c0a31f0cb4658517f810a446402b81c0a2e725848b6c1cd128d451656b8709157544f60e989bea27727ac3cd89e48f2327b43c889eaa26b257c0e88928a24f248c0e88958a24b2584891c1d11255445626c89d68e871d0c9725111937e442e0e98960a20b136406f444183b624aa04bc0a5012e159c22050ff83b226fa87dc9bf21ef07644a350e983ae24aa870c2b72c3143669df8f88a193003c0038124a187055c73840e38022038c94350b58f6233ca849c16f24f9423e1e98902a11745d4a985073870e45aa7fec58908a512a63e084a89f031bec8cf4f7f8cfa19bc2f04f6d867207ac15793b71a66512ca29823527e13d7e34b8c249eb70e2c849936c862b0c5437e94cc9eaf0f4c11983a7062605ac48893f7106651bc841416b827604040b54f4fa9a6031a7a3c5d924713cee1b1940e9e5f1d1478fc54b09ed0c4e1d3831291bb47cc46e4f11a1924b921f7c0a507dd3c2e3d6932e9d6f161c2dd90e925e9097e129825f07013abe2ee85df0d564f12085c10b0156583a731c3a10c7d396e2c695449bf71d4489d4c939926105a6fbc3a7198d078e0f19222825b0eec09680f72bdd37662e48f309b830e8c6634dbb8b2a3bda6dbd3f729b1350e8508f8d029933e684e93f484c70e541314cefa1ce22bc08480a7028e244231fd3e30c7d33a61c8862899bf0f5c3a68189073e531c3d49393052249fc8944cd5855e5382465cce7090e16740c3874f0b5612545d1924b22b2232c984857e96071a6c5814cc78b3a09141f4803319830f3c2ac808b22e132ee34d84d91efd32de2d48cb6995f1a5c062916522163092652c4d9193b11ac8b280c50d363ff2649c00b0a112ea61d081eb055e2ea2648c3b720da4ad25fdc5ad07920e7c3da947117f531d61db838720da3d5246ad1f90b5e0f5c3a781890f5a0a948ff95db2aaa537c148928311a931b626c869b25b931a6270869325b9318e270960698b30efc27080c52c09315e0698df898ab0abc19c925681fb0f0c1c283e510c641dc3bc907b29ca131407e4c5391664e2a03ac075293531363d28f6a884f18ac2134c2d8752425c20895910c0e1da2611c6070821300e1cf956897ef19c4afb4be58b42458c3b34427884e45345e0c06309552ed61cf87a90ed52eae1c481cb026e2fda5b9c1cb22c9196634e865896a31a5c1df9318967f01fc9fe807b002502b605380ad002523ae3be88ea967b19848394b0384620cba513cc230f85271ea0790e687df20cc1f7491187a64fdc0df48f98b0e1e7c2dc48e78b423302222c5af0889238e87f923484f307d413c48db873a0f245da48d7828e33ba1f7c3c907de36fa46ac3d70b5e503cb0748cda482436c9938a2323f1232e2df859d1b7e121c0c3874f092a456428e48c983924682463c7b5212d22a62988b8f0ecd229e98b84c529c9229635f8f3690bf11cc2f0485da8c2191a42ad1f90be6331a413d3290f4e4c923fcc7191ef51fc620f84210baa001c20a46698f56107c70186688d9b1c248c746698d3e5592302c7ab0b3a493c0c385ab0e9e31d497b90db26ae180433486cd0c0a4f44ab2474b8ee20bcc3a547df8062017404247d191ce104a3e7c3d516611f2e2ce83a71016288c1f4474b8e7a1cbc01045139126144a3a2c5ad0b3a172a3a0c7db2551123e95e848e8e77197c9cf471f8fb6526a386c3d11661) (q (ReplayFast.packedGroup 6 0x22cc45a8805112a41fc85992f50ce625243d493330b5e239c09188571282305c6d38c1309fe4dfc28a53338b0a16e445a88052b36526c14d933290a7161442954178b5e0f5ca33924123f206243a7839f298e4c541489416aa3f0a844df425384a634caa8ec7a51ee2196489480bb0c4a4d6292bc4d924ad546649d90611325545e3e6899caa1f0abc1e8833921ae4d6439b8207226d1cee53684e70e75542ea4d898a8f9b49dc4a3419782fe13fca3b819701ee1f32a7bc8b5100a297c77b8abaa54b189431f5237847246a20d1c1a313d92bae157833903d60b9ca5590d68e3f076c95285b88347068c38f81db0b0a48dc45e87db076e52c44bb4ae795ce0fe4575437586ea0d9c175471f8346076c2c2871f156e53c639789ae98d331a44d6471f8e3e53c40d194f707b654062d887c12ab553de2c294a70e9a53dc7b68960a9ef56c40ed8585246e22d440289db29e736444a3471f834627ac0ed8585246e1c7c45e54f1834626740ed8ba7277321ac43090888497092c1b04de995fe22ec5b64853a6e216e20d1c9bf034627b23e6c51506aa4dfa0d1c7cd034637a45bc829b10a537a699385b10f6645049a04bbda68225f68a0932690a716142da88b3110a41dc45a94cd29e226220d1c1a309b216145de85b483474ee42c282a512fa37a42da829703450fb6397885283474ecc1ce8187116622d483b8895145652bc19b82af2bb6068c1f680ef05d21c0c99f89871c9a27624bec2a50b0a37a42da8297116641dc4be898d1c9a279a4bec8b520fe22cc83b8f55131254844be54af969a39344bf5491945626baa21cf5513154ee62c294a712c12ef645a907f13d64bd44bb47cd977a505426c94430f9a16142dc88b320ee28ac45a8947100a0e7c3a690570ce625a44b58337055e4edc9dc8973196a1c64a7382e90ca242329dcc895100a161427f80f7032e4d7c2408514977b510c5de8c8183ae52ba5ded4430b0a16e445a907f19022ef449992f512912ef64028bbd0ce625e2640c5850b7222cc83b8a2b28862f0e2c285b9116a20149dc8c81216624cc5e18978a887136415285850b6a22cc83b949103ae25147268297288552461528585052e2794a48898a8f9b161466194a70b7222d4402959b19860a942c294a715ba139ca48829715650fde3e683f6a3df09748f754f18e9211ac34990c723f6133429a835b0fe553863978b46a99f075c54254cd8b0a52d626c9344a9674d8c8eb9326a95f29a46418a9ea94f0f0c5ea549b877e2f52a49c69b1565523e43194b0a9171a4ca1349c5871216241da85b9196227149a45479946e1e845264a158cc62852a3ac32b135d51c61c3838512d151be27c903699731a1c2d88971197142ce4998ef712d128561c390b306b24ffa509c29f146d27e6509867313f127ee50a867313f52b7e52485ba95572aac3328adea8d722d4440935ca8b71d8c7a25453876e52c2a1ec1ff04594fd6ae489c0a3530f348d452598b524bdc5c6937c961716c492c943d0f422e22580cac911762a92579c78d0b0a2bcc45c93f51542515c3398b011b222c2a9fac79915fe2a14a298b5e95e716149fa8aa115e6515e40288b527a94fd63cc8a8527ea2cdaa29c4d917f9459e459907b22ce2d32551cef70ce62a8aa26cef70ce62bc2579cef70ce62bca131c69704c523de1dc88f6a89707444b050458b0a4112887d3270e9a0e740c383c50de6443ca14544383ae24d2a0ac1d7128d30064b1894d180222ea3bacbf30ee93e3e0e8959c981344ec4bb8f8f12c223544a38c0913d54ffe339809d28294fd626c9056a7e31a6c7a153e587821d24ab153d589b216da8a5c69b09ba452a9e4c8db13b53ade75b89eaa78f279c97a89749653263475b896695d32ca497a8ae8990316f445a880519014ee64b588bb1361320633988bb12912f5e4f792f512f52c564bb89eb17ae251a588ccbb13d92be69808df894db2c4493b8a6c8caf195c23b4aaf94264bd452749f38cbe198c557473b93e629bc6408b150e762c4253fca7f0ce62be2531d16514c54cce9998934a71f4e3c49a53a7929602744bd539d8d26262232bc65707012ad63498ab4a14722cc44290a305c527160ac89c4a4bb1e3cab350af8f3255ea7b6c3a71ed932ee1e08cba98db16146364c918f2e3242136c1d304d9098e3cd826297570eec5d545618e8e1582051c3d7014542262c2908887c70cb41f143f98f3a0fe2171c4d9215d0b6617182d8a36f0e848db46f3878a1bca2acc3cf0ab10c061de8300974f076c5d347818c4a1e025fbd25d278d1f7e3d98bf6888f111c3ef4c1d879a30723adc7470eb5317e1c38c5ea2f71e748bd430182620c025eac1d117a944fe0e6913ea7330eacaaf4cf1830e33c29c8c3a90cee1dba839c58320e54e261d983b515652b0e2c3838b1961283e97a8a0e8ba7174c0e884d915854df61d293590ed54dde9bb81d703a24df44668ac309ce2b129bec4e115054dde51984e714692d5e26c8b5696ab138426c8b548ba7136451943f98cbe55121fbc3f907ee174a9bac235046e11da92bc3bf24ad2ff62c28bfc95db19cc77b8aeca54b4a9445e49f393e6287c39d8a1aa6e70ecca585371916a2014ac94bfd813a2ff29b6c3a50e2e1da29a8c38723054d165f98f54a677074456353338ce6259a98cd40503554c3e0f98039006a) (ReplayFast.packedGroup 6 0x201444a8aa30ce6065c2f24807818623542c2812f100e139c2db8667116a0d3440289470f1a1614339944d28ee2362403c0c311aa136409785850cce0d344a285850b6e22d4402878d100e51dc33988d991722c1a46ac78d0b0a235406384e70b6e22cc45a8805112a236445c8a5f032e2b5a46cc58529ee16da063c4d914ba16142db9057116622d455c8805112a22e406348d5a62a0c943c68585025e235427385b70cce22d41a683bf0776201446c8a6d117229ecb068b4a94db29ec82b8b2e91b30cdc14b885291ab161498a84d9025e16dc33388b5077e0eec4028b4d066e0a5c5364889802e44ec06148078b0a16dc45a880520ae19cc57747f38186005c3ca45d381ea201a00bc0170fe6174c061878d22521ca405d868d0b5e06243a788d503ae47e492080bd0ca604ac17188890faa42ac29f84fd0afe2a142d18b5e91ab005c3f980c30f1a02ec346858509b222de85185b68ba72354a0a85d28fbf1cfc11ec0bb0d3a509489483d703121d3c37a86fd1ee208f41c045d38fbe2354061878d01761a7c34e942522520f5c0c488b7073218fc152823d847a49ec2e948b78b0a13642db88b5100a545a3efc8d501861e3489480bb0d3e1a742d78735277e22dc473935b0fbe4db4183c703060d22de061878d01761a34a1282a51812262a3f9c01701861e342c285b1154a55bc5548b57157a16dc45b932f0ac63dac45a88050fe60eac5e748b7829622dcaad88d8957b2a94ab7858516ae16dc459907b240a2552554caa524fe030a552d44b053e2584544858509b2199c1df898a951304bc4b048db883a2d0a46cc24306963a7a45bc131025e2af244cc4d9210d214e5898ef714dd11f6098872f215511ee47a847b11f5005e061878d0f22005c205c40b1ec24e82205d44b13da16144b0812f0786068e26c8666802f505406180170f222bcc06187910b62068c65a85508347251c2c29457289903de9309592802f030c3c681a30cee4bdc00b81d7054a2a1200bc0c303461e347b585a11ee21c0c33b92f7054a005c5448b6301ee1364afa40178b0a1d245428b5f02fe03dc41595f5267e11f400b8898860f251c4ed8a991339068e06185b1054a1b1a061c1a30186102c466830703b616142dc88b320f657344b0483d867251a23f9c6590f4a436433890ee8e771364865440b860e102c0ed84d91d6d102e39d80c3030e0c1c0ed83db03461d3c2c285b1107a16bc2dc88b5117a41fc3ed885311b222dc34387c315ce02ec89486a3277e2de427c8ccf199a40dc2a885550b46102c2358ca10fe64b5c84d48d983b62c3c64b8af6916f214c2c281db0b7222d483f829d15d1214e2c281db0b7222f43ed9133161d20f60ed85850b7222cc83d95cd15591cee18381db07b616c415184d923c51a26a6995e48187030c4a345e591722aa2061c30701863dbc45a880503b619cc4bb40c794ba065c56a40c383460c1c063873b0e9e030c2f2818907ae16bc344883d14de4904a338d42907b0a540ed85850b7222f43ed8389288a2c6c1eb818907520abca0d950e8d13068c18380c70e76030c344829514dd1a260d18307018e1cec06182950d1117962c281a3060e031c0ed85b90e76030c459907b2b9a0a544a7427b89f23112061c58503b616e445988bd0fb622dc46c8885107a0ecc5bc846b10a6144434b8f5f20ba1b1482c8351099a030c2f2954f04f5214e54d858503b6370a39dc7a50e3f3dac2d08c12818f0a8c0d183070b0a076c2dc88b320f657340638ae307b616c43e180bb0d1a428a063c3db0b621f0c2c281db0b7222cc83d95cd117a1f6c45a907f100a1d3c1c58c970c522b740c483d7017644a4312871f018e08cc731858503b616e445a838b0c52201454d8ef71675031e063873b163208dc1d093b68e3f161438f468983b616142dc88b5100a3bdc58945d3a7a612aa11ac5af07ae50248fc40ab8012001c055931881bb4f6c11a80dd27a50c1e0d185b12a3e0c1c2e9885311b6233434448db860e174ca8f885309b237a2429c1a30b5e16c446d81a3282e32022e9c3072a3e214c5df8b0121b602640e88aa5034616142e98ac526ee198c58a45d3977e436c04c81a30f4a4bdc32d85d30b0a2c56a3585b496030c1c0e8951f10a6174c5804853834616c47c788530f522ef2429c1d118010c1ea8f81a3162a0c1c42988cd16510c1e58a81a317860c1c999951f26fe2f542c28b690b7222cc83d8ebd0cc622d444085b10aa24f0c04c935c9d7b2a949d88af497ab0c1c58a8bc326662b1c2c291d503022f541ae858508d63af427f8b5e96bb16145ae93f589fe11ac42d51d5855e0ce48ea537f8b621e94aad5333962a547c4294bc3962a547c594c58516512c56183951f03462f0ca0b85b121662c525e1c1a3060e547c5e185b10f52556a5e1c5b1178642ce9d98550978716142dc88b520fe22cc83d957109b24ec45e14c138b621542594c5b9116a41fc9fa4307aa3e304c4df81a30b620c1c2d788db91b61542183c39d03460f2c0c3874f0b0a16c459485a90f524bdc5da8601261e42cc27c8b79171a1a1403885df0ca219341c093d701ce1cfc7779141060e04bc7488fcb058e2542859c29f12c2369e2dc8cb9916641ec9684b298b0a16e445a907f2ae2526c59493c709ce32e2594c4d9053e2ca2609d51f0346161405c95190b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f2168c2ad071a21943ad884905a10946332809d04a24bd23adc74710c62194324907f29a90af656d8f0c849b08c43308747049a0af43ad87f6857f073c962424d8e8e20d415f94cb0499103625a9139081a217a594c3651ec92c761b280ec9637002c00381509633356c78e81611cdd0a461489556962b019c0a44b1381c2469a475c6250bc115ae2b585731776091a445d09d0e4d047e003811e8fff164c61f47858786222a205c7a5029e0e9405d869f08151dfe37c8f6686f3073c1bc4457871a08c422b46cb8cea1e9432c888d17ca0d8c34f87850c3e1bb2282c3651871041615a81050a09134e3d28659225202ec3128be486bf1e9432c831106bd0f7e36595bd27810b4e66f91f88477169460e8339160208ecae2419587620e1c1ef819510c90b3e3ff85572a7d06560bf80f5055a0652161c3a51875090626f84d284770e941ea87170475065642488050332065416782d30ab6092412082c28583031434b93dd058247b211dc71316264f0489b823b04164d62021ccff0b4a1d3435186a511d64f04ab491630a0646e43bf80430a660ddc24e4b138b4a23ac11d93be960319b433d93be95fb08c49b9886929e92bce1d585a925f64c3a562d3571e0d213632c8f89265e158c09444578d36348a1dec231109a212441c8865049e115c9a8435f8cb21e945f291630ce22b149ad434d831247e41eb9129017649ec952414f8cb21e941de814f0e6e0d32181c3c1026e1cbca62830312160d7c7d34aef8e9213fc6a694c490db0edc4364aed855a0c9caa64ae9839653e45b94ae789ca50aa081c1030222004a56ac5a921324bcc97b833326812b169df8e64957b1a1c77c4abb8e5e28ba55cc59b0f6a172a554c0ef1d3107c60f88012954b135c6214aa38a521d9a0d2cc7903492a6e3328a9b25e929d61188a7495374ed447e4a838d2a4aaa445c69508d6136c4454a758d3603141974a6d8f123d3c3c34a5d874a2cc2445c0c51115158640c856091b34efc92648d586ce08e49f748b7aaa6500a444d35b21dd06963d580bb07ae06242d5874f0b3a1d14279940f23f2069432982f690a7164c331809d0ce62284669480787264ffa3f9c32717551fae3a58a2e8fbf08cc1e691ac8ed31c847a9471f94a628dc3ce8a4c8bcb036c3f545d3830e0e9c65145418b220fe2265d3e129a61cfc37a86fd2bee0e0412b868488171f7c89443ed8ba63bda1dec7a50cb24df4188c5d506210d3639a93bf26b64db2188c69f186d0c1e1de872f032e155c8be4305a9ce1c6432882e904b6423211ec4e12709065e515813107d905a648487d52155030e1cc904e80df274c00bc5b101861e3400b83db00de05a40cb823d29762fda11ec0c3002e01bc3d0858515ba2de486a41978186005c03787a10b0a065c3c687a103b60f6c2d88bf7153622e45bd83111b21065e54d8b3b16f2415a0b4c3db161501be061878d002e01bc0cb816909b252ec2c290d512c105a60cb806f002e030c32c81db0f1a0c1405d9129284a1a7c1838169074a4d643b4867126b64efc11e416983b616149ea88b5117a20143ed944d10a629a40b48a74860f02ec34f86590cee3dc4a8e8be5060d0c163c6871f060a22e426c858521aa297c5568bfd15ad0c162c284d921aa297c82b8aba832f01bc061878d081601bc06180170f321e342c28aa109b2076c2db9057116a2d0440288b91b222dfa0b4c32d032d01be061801700de05a426c878d01761a340ed8585116d05a606180170f3e13640b44197870e3aea0b4c58521aa2b8a037c01700de030a063c32d02d1005e061878d002e031c1828197111252ec5854197860a030c44484cb069a533c3c68a8509ce16142db88b3116a201444a8aed0ce6065c45c8afa869b132c18280170b0a2a0c57e81d70699132e4448305018e005c06184cb09ce533c542878d0b0a2c2c66285a10b6e22cc45a8805112a065c5af44cb860a005c5b4434d8ce6201445a834c860b031c0c4801701861e341e488890e9a0e7c26595db225e4bdc9a0932721b64d8c30091cf0d0a06fc3288381060a1be2265d41511121fcc06380170b5e239c2c289e509ce16dc4a388b5112a2014459819713b50c4640288b503572de42db40c7802e1fcc063888909964cec00b87f3018e22242658ac7002e1fcc06388890996030c3c692f72682180432d83ab030e1d3c2c285410d0a194432685e509ce04bc2db8667116622d41d783bf20f6226c4408785070206c439480bd0a7e157c249809903561be41888293163d17965aa812f0e9e16142db86671166459c1d783bf20f6450c1c08b1d03620c4485f4541802e1fcc06388890996030c3c685850a82139c97b866f268218041d58187025e199c1d783bf07762c7c5a38233186e1a942004541802e1fcc0638889137a132ea25896101861e342c28b790b6e22d444088b3113641ec2d884f907964bdc9a086010cb60eac0c3874f025e06c42f286850ca219341c093d70e5214fc2a0855f092602640d582db01ce132c77545e58b6e22cc83d829725ba06c21a6cb550b6d031e00b87f31112031c5df8ac7002e030c3c685850bca139c542812f0b6e415c33388b5069a2014a3b8b3711722d7a2f2ca8316aa04bc0c085850b6e415c33388b3166a0d7445c8b5c818f3e3c061878d11aa201c0638a5f09ce16142db88b3116a) (ReplayFast.packedGroup 6 0x2a141cb95ef21ba03bc04c880f0ec22d4a25eca01077e01bc39a878d0ff228d45af812f2b3e199c8d088130faa20440c084ff0d5212f45f04a358f1a1fe45b64a0180de348c39aca01146a0ecc39a949b2342161c83d886326e628e49d982a314d528e61518b088e6b280439a93b3199a16e445e87db054628e239aca01146a0ecc0378c970b7222d445e8805112a1f6c51c90690e6a571c56c473587423644530873515d6295a51cca01188628d6563949b16c22a1a500c06f074a527c4468719140241a451a8a9b293528d652d8c7f15c9280603783a5293e1c6450083b3146a526c8d0858320f6218c9b98b06946b01bc1d2949f0e322804621886b10c2214456b4a01958e526c4fac58316bd1e6e4c580a5055227d4522879b140228d450383b30aa21fdc4fe4a3594021e6c9d98a3504da15445274a358766325c8ad8a08940328d45008c59147129162d88bf7148a328452c949b138a161c1368a9c94b333342dc88bd0fb6328c1d9863b0fee2982522cca1150e526c2dc8ac914b222d41cb880520fe06640cd875f0eba03bc04c865b0e064eb24face9928f227d2502ca01276228a24face99149a02944c58e99148a27d413689f101ba28124faca4513ea16245008b3314692916a3c93b3140e0efc6408a450b06350a640ca0704da320451a4e99855239962d8853b00dd3286834806e96633284502479b966228d43cd8a3896130efc8d0907b1166218ca4d88510b0e567c9b98b08948728b4a2a8a429cc716e49a488bd026e1f6c5148e4da55228325cfc0ef077e526c0978557173e45541928729257e572c89b4c058f1a30126f4d29125a1203e8b284dd101d370e26e89ca95c31a6c34b8ae09ab713749a24c7fa92631fa46ec23111ba17ba6a6c58524ad17961cb934b269216e487585e494d7285c4e28a6a97972f2c9b94d43818a4d2a691c78d0ff22b1c3cf8ae299bf02944b04ccf874a2232666c5870b12298252dc5890b06296a651c3b307ca44cc1c48a9c994327c44ff886f1411325e2c3858315b12a0e3308395150532068b284e1269d310e1d994b1155930ee1da915c963f42642b4810d030e0d141cc83c5055e097c7594ab39566074c58f45e5809617940cc4c3987961ea498d41a3826e068a61bcbfd06a530be273913e9813579c0374761880a427c3b08ebe8ff30e94a1945518b0e56d229dc7f90aa1042e484872f0faa14ea052c98b014a267204bc10b012e20cc6ce46ff8dfe0ae2600c5d5041910268eb90c928c50046008942882bf10240b2815f1c952fe6a5f940297771abc93348d791ae51646ce48f79a62357c0ac8d1e829b109c03e93c4814b053415080a48d8f22d4428414d8d8e053405283d7263647e405e82d3281a16bca09878d0f5a2fe45dd897713d623dc4f24bfd8f4a22e238dc1ef0e350536052814d0d8d2fe64a4893304c625125eac263122d05362d783d70e9e06248fc924128ce08d4a9786f3029927e64fc8a3c977726c44d6826312d513a62749606814b02944df4bb396be2db49468a8489931324354453b8b1205fc27f853b098d1b1e5dd80a50d8e26fc4f68589054e0f2498d878d13ca3934486886109c216d229dcbb30a752f3e394877729c11b1e3638947079242642b1941296b31cbc27087748d8f16c45ac86c726562a125acca8516de04349c6856321224cac8678b5907822d5ca708bf8977f1cbc53d4b0b874a2c2a5ddcbbb177d2f0e9d98c1296c3161c2c193b316c12efe2d890b3128d2ef60378a369553167c2778405213e15d4554853297772c445dd87910f1a0e94a198794977727b434d892b078216240eb9264975701bc8614b738e5e2d7627390ae81bb0e240ec858901b92d5634a866326210d4e1d28352966b1a5c82a4b318f421e7c52742c38b4a19fc1614829870e5262205ce4d14562d321aac72f09c2131a052c0a513150d4e38c88b9293e1f02055c0ef01324eb2052c99d07b616c405283a501561e349d18b0b24c602eca5d894713a6547432c869f03b225dc9ac94b926d102ae05280ab265643dc41440dd89c21442055c3db0b6202ac859936081570f6c20585b101ba2cc4055806f12462de42c2846b21121444459835506a64cdc9d98924966316c4ad88550962301bc49540dd87b606242d8955b01ba57ac2dc88b5100a56c44a3892b13b60e249b2440b87b60aa4220840b12ee31d44f64829a6560ecc3fb894685cb16c4aad40ab815616a41d2874d031219fc7bd909701624fcc9d782c30e261c5c7f48107236e0b841728f6d0b5e4f7c414910728c24f2c8d840dd9fd203743e04b0b8f1a52dca198b0a9537162491c40a587b649fc5988a9b166a433c9899099062602942b188332982070405e8b1113a52cd61ed927f076627ac4958587071630ba54dc3db24fe2cd4867931301322a6a5a1d4bf239d2cd6ab583db24fe0ecc4f5892b0b0e30ba54dc9eb12ee2a6c4e94b31a1ee27ac1ed927f07660e2caf5916a965f14e479e4adb961e41cc5be430794a60c1c5a7485f8b62155206ec5af01ba4902424c72f02d228aa41acdfb0a111fde2c48f908e6b0ec41c5879f0b0e0cac65842bf83b6246a126c38d077e0932148c3b5057d09460c4874f07ae02ec89491f9052249020cec5950e8e0e3404e825125ea23d447f86490fb20672206c7370e6a19ac206475b877e)) (q (ReplayFast.packedGroup 6 0x1dc0378479047e12ec9238c13080a142c79881e903d60af2083ce6500ef0aec183820900ee041c03781b105760c1c03b82090f1a09fc3b8810700de12ec3aa814f050a0a7c17281a2850b01bc503427f841201dc083806f05760c1c4fd8a128413041c03b806f182608245fe9287097616e414288b50ec2201483f827f059a15445078a32859b2ff49d98a41142e19cc4fe4209820e304c0378209250e16e445a8805276601bc31f4209859a304c8ea8208859b041c25d8c1327660b62142c5b9116622d483d907f04fe4ec41424209820e01bc4fb85b9116a201431f41b1853e28dc3cf8a52820f24ac03b81070f1a1fe4182927e820f0d4c083855106a6041c4e2807705760c1c0d88209276621dc166858316fe333c5be42cd938a08241d1842f19a202f4a6c94050b7222f43ed83b5269204ac19182af25d20c941708cb1293e0e1c5874209953e333c55041b1820e0d4c182807705760c1c0d883a3276621dc1048583076a2df4583949f070e0b6c17082cd16960f3431e948e84130c1415d830700ee0d4c08381b110ee0ed421785b9156e33449a488bd0e5202f409587db29b250141048323a5522bda0d8c9c50b6206c454d8c37153d06c64e285b9117a1f6c1da94b114d1041e1a98181060a041c3a385870b7222cc83d889b06464ecc5af812f0362132499b4323820e161c2dc88b5100a0c1403b85b107f22a141918afe87f31d545d94107860a01dc0838b6f199e2db2083c353060a0fe49d989f5085e041a1fcc30507f2162454243f9a94e0d4a191d07f072a1d7c32d95d50e0620145548554820f21dc083934d07860aec1839349269645f409580bd0e52536400989a304130f34104832286a712ec4b0430594b201da0ccd07d2551030e53b819915e901de25d8077018601bc95c928715be22d445e907f0fb609fc52b891f14024aa450b83f914210a165168a0d25ea28c213fca0314124bd44ff40c380ee0aec183827f0f1a0a14061806f28f1030e1e380c2850b01dc13f8bab0f1a12ec15d8307050a49649778688850b01bc4fb8a07149216dc459907b0cd509fe2d890b314ae01dca80835300de0aec1838c1304fe0c945de83e710ca21ac4028861146a27e213fc719055e0f341d2827f0cba53ac0ff883d0e3606341bd95cf0fca0a4a13fc2af0e9a0e9414291a9079a09fcacc93ed0e2e0c121a9ca5700ee12ec1fd807709764ecc1a943fb80de27dc50385b9116622f483d87db140a4ec4726435380de281cad48e6305cb0ed41dd8a2885b301bc4fb85b900de22cc45a907b20ee201416c88ad14864ec494b8a7e85b3280c4f8867313fd01de03b913b05ca01da11dc01b03cd01de11d8c1305760c1c03b9247080a3cc42148c5b11720f549d9850b097609c41a981ff183a20f419c8f132b1e1cdc8a684251e7a3c3430d81ef2b9e382c16c829286a7052c1a98eb0847712ec15d830700ee16c452b87c30476052c1d28c1319fe1c64a7383df15d6155428584790852101475084251d3a08847508ea71d563ab42f483fb0c1e49aa1a9c735025e0d4a39ac79b116622d483d907f0cd62cc21a9cccd0b7222d483f873512c501de60983530a1612ec15d830704e2217c21484051e621fac0ff84251e263c3410f822100ed2c268ca95588fd7052c3f58ce31d610d4e2d88c1314ae0d4a144c28919c12bae4b0812f17e12b662d3868b19ad2b2632f8cd293ef16242c289f6860b1d341d2830507012aeea8188b4955f2e4c2994a87837e070c8f392b294d74acc01b923091ef412c80d85391de9057e0af88f694c352841764a3f82b24a824fdc79914a922b655d8a548fd71fac52a463f93f628fa25dc4bb05760a74183435386a61ef216cc2bb084a3c349f5821f043a0b646de8d451e4239740118165120912ee31f84ba8e4b3bbc7e581591d2118fe39282bb060e22b41cc879505070f4c0c480bb22520a0c31f44bb897601bc39285b114924f3a25dc72505760c1c138885f182610a428584051e621094786820f0442087c78980779ea2351403b90bd097506661c98589033122b62d8947917ee2c2c037463f8d4a18fa392c2bb060e16c4392829b0f861f041d285af07a6062484188ad2482032414093b719f10c161d2830522dd296e27089d885d70f4c0c4925f26b20baa52cc2bb053e0c1a52bc2bb05360c1a527c20321012916033814c947b13844f44a39814a4494183475b909224722b0c5610eb528d69c58a3e94032abc51e4307860e24aa407c8b320f619ac503479b983216ec2c38a528cd74ec448e44bd87324b2a183c4bd060e19ac34fc2a7227519ae18382e58f1a0b92183c4bd131602941cc8961077e04bca4d855722aa1ca418383c5055e0cdc5cf8d25041e0b9a205d401183d0c1e4b083bf234241ec45985bd09aa04bca4d855722aa1ca42c1858700de16c40a5840b2bce2df43358307171519ae1cc83cb0f5a30cc9eb87870aaa1a7c2b784ef22d219ac12e93e28817526c2c4858718261e6c45c87a927660efc8d08817121a526c2c4840b15411e6e9d98a9e8ec30cdc1e294848e6b2b742f78aac8d531ea445c41a3940e294c52a83a5111a053c45c8a3f2b52068c51744bd92561e6c4c580a500de1cd425e878d0ff249b225ec735140212f41df812f00de4ecc8d0881120fe201451a83bf0f1a1fe4543866709aa) (q (ReplayFast.packedGroup 6 0x21bc4b44115916641dc45a811d022907b64c989bd1382138406f41b1928e062400c874d21fe0f241cf81e326aa0cfc0a0817d09aa307c05f830907020ad414d94bf024e0b920bec5b5116641dc0be8141067e4d54143831f0e52279486389ec82fb27944f692b5131504461eb92410b5e1d3c0c485a529f631dc9fd88ec82074f94a2e40198032040c9d995ea8207304c00c8581213257aa00cc323003200bc588936127660aec51c956f19e22b649a685af001e032c9a989110256040c48f89c3134652a44dc410383b624943ad892e8033006415d817d053a029205fc1c314d62a1a00cc32305520c8c05f85b10032040c1d1932b0f860a0c4b04103805e16c4804940d2bda50dc08187c303d602ec37a955c820757b403f834703da50dc08892410b5e0f54389871727824f1483182011ed208b200cc3230b621f0400c932b219e1a1c5bc84f912e240da00cc323005e402400c833b19a90066017832320121cf42d887c10032093c17581030a92307c27d90408207042c1704019805e0c8c804873d0b621f041388153074a22e4127810303620bac2a6816f02e210a474d8d9b003216948a9866d26fa183410189051f550bae5e781d9177d06c65bc81b10b69040e1a383d3037e0324065810305d5093e12789e8868b13844f3423d92f627a411e89ee86470aec0be829b0149042e4bb823d13d225144d689d90216321a0c1c39503050b864d889e713ba0d544f7424f935e27b49128b5883c727944d7835513d905f605f8960822b25ac4bd950512e9013e09b84ff0e8e0604273865f0b6a411496188b3116a23fc237846d20f6226c440930b23024f74855853d15ce12441a7870502fa1cc402783f6817f00bc0e989bf035a02fc892802e817f0454867810d2c1e02640f19495017e25c41708977072a1d7c47e8839049e08c418ac29b13150b8605f89ea83c7078c89e802e83c702fc0f18114851f29242da41e3805e06b489285b1005e0a9c0d6829b021a583c867941107321ee4343897103ba38b40f19302822b45b401740ff87964c543d4834529fa330a061c137109102fe0179123005e4cac8b6404b8d26163a017c04b057600bc66f404b80ee0a3c8e1804b25460c52025c04b00ee0a3c8e182e129ce196c38c83a5005e262c1df8181022a156c2c48a8514d208c49b9838715fa218c32481e12891012e15d8077051e470c1708a4b005e262c1df850b02a64d2c2dc9349017e22cc45a88bd026e41ec40287db01fe4dcc53b80c32ba6026c02540ff80ee0a3c8e18a4b01fe2992170c077051e1aa465a93a5149600bc4c595eb077e4d243f48137258e26ca147c2bb005e02944b08077051e0c54a0e8a96851f0aec01780a505c20a3c03b932b14bd0b86147802f131601dc170932b062a160c5408bcb14cd0c560178da6860f4dcc434882885c300bc1478077265630e454d82bb13160efc17083c5055e01dc1a280a50b7222cc83d863d14c50b8654d9349026e29ea07fc02f13160efc2c480fe851f0aec01780a5051e258215ec137135d0a3e0178de881ff4d2409b896a805f00bc147404b836a06cc02580db01fd06660cc81b2805f0a7403b802f057a16c414d87c305671524923411da0fe04744d8886f1359047653e85ef169900be14e8077057a0d1c945871905660b8408e93c328764e94a7388b9005e16c43e093cd07be087c1078221086a473c8da8549095e018c60f8d7b0b7a22f44b7874113690ace03b82bd14960acc5fe81a285670af4a7388b90e3201dc08a85b1068e4a2ca1d837506da07bc18388b3056641ec1ed83b520be1f040da812b07be02f40bd821505250c1e18385bc85670af403b83470e3250ec08a837525160db415981ef1496539c459907b27620c5433685e10406544c4d986a913450c5615e88b9116a20142d883150d52564a18ac29b0f810c1e03b83058a92307a175c54d05cb020c0bd42e1868e07bc99e42bd857a01dc995897705c20a3a166c58905990b8617082db152a160c1c388f085c30b6c1c9858911e10b6e14d89be85b31d0445e42cda70627b215ec2bd12ee26fc4f58c63053e279215ec2bd27660a3c1da855115b50af6ac695eb11e20a3e0178960850b146424e427f855e51cc081827b831a48da0f1d313219e56fca74815081db078c4e9402f805e01dc076820982e24902100c3a50b5e0f4ca308a8b05d503b60178077281a16c414d802f01da07ac2d783d300ee50bcaf694370dea1cfca308a4e83d716bc513912881db00bc03b91f90196032408185af07a650bc3a78189074a03b40f582e705da34cc159871727824f1418a94d3151608b20f5c077005e07b4af640ed855e0a3a017c07703460abc0a08777067651cc8ef820b21224d542b680c9020605ec0768911005e3c1c17641e9840208b20d8c8b320ee52420d1c9af0e9627b203bc2bb060e01dc08381a3052e0a64a3c41a3820e0aec18380770b62068c0d88297287e3e3414c8a4904f506c603b82bb060e0a6408384bb03462f0c4fb880f15bd068e03b82bb060e16c452b943f03623e3462d8299034601da0d8c07705760c1c14c81070976052c0d88bf11d6106c603b8a57034716c40d1410794ae041c03b82bb060e01bc3c685b1212e0a645fb410780ee0aec1838299020d068e29d87c2820f01dc0379069057616c40838a570f86) (ReplayFast.packedGroup 6 0x1354089830502fa0a0c255952f297e0b848f3840c82fb02fc00c809b008608f408991f90a92032406590fd248224f44ca8141040e090445187db02fa13744da4283817e0f5c3a7818900320a0a11ec23d017e044c00c804305730eb415c924085c3534c8e0948685730f5c3a781890507039ca0541c7881e071a11ec019017e010c08995eb013647e42da80c9019622cc87e889b2482081e394859f02560504419853f27c2103c27e91e50a65044e0218112830b0504a834113817e44a42d886d70f85010e05f809b01220c1405f80432481024633a84d2808702fc0218427013600642d8814101ce534c9f081130b3e0f5c2d7874f03124fec9ed93d10c4a02ec3d280908227050408994fb2bda103c043c3d70b5e16c41048549285e13ec78c90d31af6021a089d4fb2bda103c081c5b104121524acb84fb21a635ea021c0bf013600642d891290f4a4f141eb85af2482503409d804327b61fec15c8090808744a43d293c50b3e57b435286a30226103c8b180430a9214cc3b284fb244502fe4bb80bf01364bcc0818185274a16c43de933929d2069c1b2941906c6152427a8421040e05049aa94631222481c01b84e313a64ac445d89ca840f16c43de873d135e1cbc2719040833b0ab41938c4a830b040c05f809b26720264979897b13ae2f5c4f788fd0cca220c0ce4103813602fc0d3836528324ce41b1810f274a4bccaa481e30a92029c0568833014a06fc474805712ee05ec4f687490b621ef41a0873d162e08f4081890704821cbc1568d9b1a02409c1b084331305040e11e890d10c216d42ae8587040d02fe08180bf2399040e4bb80bf0172061404d894705c227b408a810313a602744f594470cca0a0a081c17f0b420a7c3d9839f263a07743718103013a374a170c9470b1202fc4e990ff2411040e4d38103130902fe4bb80bf0136093e2a4923a817f061405f89ed049e3d54159c29f1315093eaf58bf2840f26c4081898c817f26fc00c89ed017e43ec10387492bd616c41db894702fe27ac3de874b135e267480e948f2a36050425f96150a6e3ac2120c4dd1349081e4df95eb08a502fe04d81852bd6167c33a90fb128e429c45a88052ba602640d18141079e424405f856f09721bac5514185840e026c99c8099274a16c497987bf030a25c4120824f13a24f1c141c8fd11064d72127c09b25e625c434393a50b62093c273946e849f26dc1db92988483026c9798971274a16c43df8687257a51ba103c1850172251c4f28977030a2de44e985b109f202743318dcf171a44249128dd084074e9c4eb4185813606149d281e30551061612083c9128e162404d81890b62080c0a0909126aa15bc05e89ed053652fc8f3952d061206141038989160625d20c2c33f0f723d1c0d88365063a061418c4207867e0e7c33d866d1bf61784103831f0e52042a101c203135d090604d85b121f61f041594203928e026c2a48589183e16d44599077145627b2048c4750e9a0624841940f0122489ca9641b186920fc20bec1d90dc9049e1c281268137026c0be88cd03622ddc101824f16ea090447f886123a216d2127c8cd16f9090697a8b068407026c0be81b1119a080a0d8d24102760f5c2d79467015a05bc40e417d93b605f40d889ed0b06262ca5a89d2847b4b2451592df0ef106c60be81b10407080c118c9eb220a274a101c01912d2265c641899e8363026c993936302de06c20bec17d0136078c05289ed0403262c3a189ea83db1a6c9ce417d813627b40be81e3137e579c9608583268a262a0bec1e3014a436c04c932701de262c4bb817d0d3608c44d79551065d078eaa481b1027636dc41941b187a624440e1810102d615b458e419da6ba275a0bec231070a0c9c1de93511936219438188372872447a04dc09b13b5047600c8af08137026c42888b5100a00644a3950d1339045600c899c8137026c08e940d022a25cc0d880a502fa05fc0ec89cd1352261c4dc823107720b4c0ce89dc836304544b9811d013602e42d8817d03b227348e889b9013a0b4c6a384f90d0e25c46e7417d9282045608e9241025647e405e809b151a0454052894703b203ec27f87e102fa0b4c0d889d4822b0474920812b23f202f404d8a8d128e07640be82d31a8e04520bec1b1136d04764ed809b151a251c0be89ed014a274c26c811c82fb251c04d8a8d03da05f404d8a8d128e07b414f81e282fb0a7c5bc817c83db076400c896d132626dc4728805116a2d5c2da41b189b211ac2da88b3110a226c26894312155049e193886c823b1d2407d84ff02fe16d445988b510b6201444a88e10a2a12049a28b2282232efc550409b9536276c4a3809b248204ec095940d23f216bc0ec817f003213fc08e811103623c2c3d680a5297e44a407d81270e521f8460b853f12f226c44c6889d055a0ee41b041b19326270407d87e0823b26fc169811589fe06c400c811d247a413204dc9db0136251c00c811509fe26740d8c0fb0fc227aa08ac1d92bce26fa04dc09b13b5042e27086930ee9026e23c8947036200640ec81ed0136135427f83c9068a042c0a080bf0cb64e7c47d8897247a1c2428b409b803216d445a907f023a13fc44a85170e161c1c06f8979100a238404d89e701f61454459888520ee08f49af8a2b022a4d5405e84c70d26090423883ff0e5a41c208ec99f1336)))) (q (q (ReplayFast.packedGroup 6 0x1dc48d4305860a274a1bac1030f1a50940524353933a040e1a981030f290d4e153835286bf0acc4954355908e33aa1a9c10327410d3e193834e855b53c44f642ab93da262c4b08ca513a50956062898c82d706241d39467062605ac4394103820649a4156878d05560954222839f225202ec31281890796040c3a784ca855b0aac12a844500de503449542ab8f1a095415582ad225e45ca156c2ab052e2584155878d04aa425c15689d305c732bc4c542ad82062792155c3cb0f1a0954149839f0e9e0aac15691730b524d0497b83e921b61be41c0865105363802156c39f0f1a16c40ee86990b524d048a083e88557258414d82aa85130a244c542ab9316040c144c9e5291a25da12ad13b02070a9c4df927f0f1a040ca129129017652ec312868d1316251c0ec8255135e0d7c8fc89db017a543454c88030e06221463b82e313a5095632c82ad064e095438191631096276a12ac3b318ee3dc44e9938712ed040e93f86590f1a25840e98255135e0a241af89db0206262c99790d90556158c33883ab0ece251c3818a9882071e348b283051022274c402906b020509564b081d304a90d3e1c294d6868b194c2bf433f87b21dfa197c3652ba10c8ea708b6e837f108495d8063037d0c4641981c0860b161444c42eb8abe1332172c385192108f6273823c85c3286c5058a21143e1a4c0c141eb95c207ac55842cd876a07342c490a7059a179216cc38f116a4ef445e42d3875219dc3d292af05550b360e58f5a85731e3c541427f867609fa096c1c90259031e0ea80c683f70e9c0fd42b382a6302206ec7a101b90aae3d2884c84bf000412f426d8f4209b2149c3690ad50a262ed83108317062c3ef410782a6041a141c2bb147103ae07586fe802f11e400b406f82a601ba07ec79901f9093e2518634847b1e8428841fb830e1002071c18b01c506d622a88a8822744b430240cb8f4e153a021c455221900d64bb80430a9200d2021c9c9047a06d40e685890086044c0fd80cb056507ee27489e48227093c4f5823d036a0e4c2c48035008600642d08349133a0a0c4738bb50f5228ec60f871503f601c47e582c702250a0e11e81b5039a0b344f2424f854e010a0fdd1eb043e07ea0dac043006a4e944a34035806a25da08ac38f036900d601a89da820731ac4a340358086093c08a80190b0600d44f5899d10f6037c0778dbf0b4e25840c0810313a5093e08a803500322674127887b01f6251a127c193241e2522120c9d718e22612103c09911ba253a0f5cae11569045602182a70229050e3d481b0822b279400c8043022a00d499390db12c2267408081eb06924c541a4838d030227b44c583c316aa47244e982ab055a02b44d78143078a4a9a0f5c29b008504564f2823d022a45b44a3858318d6201445a9064836b160c07d81128327258c0e68948823b25440e689368227073455d85b8820713fc97a88f50e8e37fc0c94043937e010c08181d3022642241c283b503a64572089c1130239010e08980431609040e0818113847a074c08993b9076a074ca5841938d9a4bd2089c04313a504161a0943c808726fc4bb8043022608f408282d911f216f426a81930d960c120c9c5491b85010e089823d020a010c16c85b910a216f488b83ab111a296a09ec3ab1119044e082823d076a0e1c61d89ed0326044c2de4105937e00d48854043937e08f44a381d9008602f41da8c7d0369021e09e8104808700d4804808700862d5c49d858926e216ea021c087008600d480481eb2112274a0f5c589116a20149ca95aa8087010c00c95eb28e21cec49f4087937e081c0f580352012251c11e8115010e162412089eb1eb6093c2dd42418f4a0d7c1208df9018a1fcc4bf4087876a021c4ed42418d420f544468c770f4a0d7c1b3871105120a4a103c9bf12ee251c11e83b5006a40244f68ffd0226523a0f5c9bf006a402410381eb047b00d44b04207806a40240218933128a0e1c1da84e12bd6457a0f5cc8b13c905f61e0914a822741ec83b88a6820700d455640cb877e031426e957281371384865408781f63262021ca5f006b00d415380bf006a010c04d93a505a616c427c8b790d0e02e44b893951b9d00d602180bf013647e401a8b432672010c8e680430136152405f8087006a08248fc80cb0206006415c410399da16d445988850b6213d405e85af0e9e062489493c50d1a1b442f986530206148c6bd410385c62dc201ac087017e026c2d783d7285e47e410480430e9e06242d881eb0192040c99c85a3212257b4831803527c211dc9e894610c5a08b2081c08700320eb42d880bf03d647e41eb874f031249040739284819716c43e186550175021e05f91f9008616bc3a7809b0312168404386590f4a134c05d91290ce2189432993d0810f0aa404d80bf008647e42d788cd022653ec06485a10e9e062404385190a5215fc23b94d30c9e1dbc1b290e2810f026c05f91f9019605340218b79003250349f08103010d044ea7d86552789010e05f92410136167c1eb85af0e9e06242d8854902de010c9fd940f0afe149428185191d7e4e4c2b286df09f5010e05f8043248205bc2d783d7013615248fc940d05a6167c00c85b11e1657b427d840f2a2a418c9f091e50d062aba021c09b017e16bc1eb80432672078ca074043817e0f5c3a7809b0312006402183ad047a) (q (ReplayFast.packedGroup 6 0xbc14c8961027a075c0178ccf030a27ac081855083770a6405241ab853200d2017c02f02d6040c00c874f03560f5c04380a52142039c8fc93f728ca43ea0d5c02f01ce44420b5c08701ce040c0dd81ab038e00d415f816a838f021c05290691eae2c420ddc93703b2264a0d5c08701ce264c0e98950805f04f40178103052a00620c9c3a1067609ec13f82af1d6651cc0f8416b81ce021c59b402f805e041c09ec087133900be0438cdf010e06ec09e8185010e262c0b58589005e09b48348a72805f00bcaf5416b931606141d981031a8504f68f08cb9035500be0819069005d037e08180de822b160c081885109fe2e9206ed1030069026e08190690069024608189c10b9e26e2043c08702d60242043c091010e039c466911081230244073809b137e040c4a395eb1995026e048806f010e04f44f281030122061419695c123350246081811d030a026c0c98087038e024408a85af075219fc7bd8cff0e22040c4a395eb13ca0374832898b117a4eec9e087db2b120a220e3c1150326040c08e80e7137e2a3c04385a1189a0e144e989e5047a066e14a898a8327045408189db242e201436341158336026e08181150326061408e80870b4231344f2838502062584af5809a8327040c0c990690239064e0438185032617dc5bc8385020625844e983b50b0a457a08ac1c7010e04544a38103182600d47bd87031532276a0e3c115010e04f40c2838513ca138408181c7006a281c52385832195071e7bd93f30e0603bcafa89da822b021c15d80e7020656a40e38115070a064c0e689e505a64e248b541cdab521acc0d588b5100a485a08ac103150a2b1c08a8b5e838f021c0e381930bee27920e3d5a90d6606ac45988bd0fb606141c295a902060f94478835b06ba2b449fa8ad6824b0394092419b919a021e07380870336076c4df419b810e27ac0c2832d11f2040cae040879256064c081808702d60e9c0d390690462276a0b5c0e721f5021e0c989eb0206173c0b58087033621144ed408782d6021c0c989eb0337274c67491da810f06140b5810313d6173c1c88587128e276c0e689610b5e087445a82d9100a41fc1d895dd03361d7c3ae89af01de026432d87030282021c0e394e2843b161c08185b8839b040c2e782cc82d7064c15d874f039a16bc1eb816b04390a2637289ae843b06144f581030b0e251c4c583b305b216e20e6c10313d6064c2e781cd2206276a0e6c185039a27aa0ebc10312c2274c6a6898a839b040c2e78961059a251a0c2c0e7137d05ae84883a702d61b5c0c241938206047601a892a81cf0a6c07340ff82060a5c01a40e781ce02940c987a907960a4c1cf874f039a03fc08e934125ee4c9c86d825d2a7253fa0e6c0e7014a0734073819303ae468c0dd41d783261ea414f85b101ce02940eb8103247d06ee0818019006a246a073c1930f520f2c149839f0576039c0dd815300de08740c985a5176a16c44be8cc2843b06ec0e6c193020601bc06987a9073e454c336865b02a6005c98a885f1bf2304c10e8429080a142c6018f0d044e084c1128f311c5618347a88f131a8a007486f887117221ab491686c48377064c3d4829f020616c414481cd234614045bc84f9006a06ea144c1930f520a7c0819097006a075c99280d3183206ee0dd8e22839b07340c987a9053e040c2d88b7909f2034c711939b14dd073608190610576064c3d483cb05260e7c0e680e7a98e44a43129315248247e4128830f01ce446c65583092bed07360e6818f03ae0a242c4898b12c2040c5994289853e040c4c489d11a9a257a0ebc1930f52040c2d89097006a1a6415e419393d60a242d7819300de0f2c18281d7138e251a182c0a50206173c83093c9128d0a26144819302a60a0c4ce42898512064c03789eb02064184182906912610c162c381032a150a260c9829f02a6449411ac28912c1064e4958193014a0aec182839b053e0f2ca068185a48204ec2d7946723f206243a78235297e0e044398eaf0309064e495830503260a7c4f589e512c2040c9d2906916ee274c5bc89db01be267458f9313135e013e04c804e86bf2d341a9cb1f1335064e4c59173032507360e689608327064c14f8353126231644a24353853e0d4c62c896086a7040c4af929122c9064e4c583530326040c4b195eb16650d4e14f89e6860b040c01a8a1d060a0d4c081803517a90d4e0818035053e2932182c103006a24b2147c103006a24b42c38917226a17bc46e88ff01322184873828e857b040c0dd8c56853f0aac1af829f05560af43d683052aaa24ac4b0898b0206526c2c389ea860b040c1528018857b1eb415e82ab128e5094052810320c224aa15ec29f0f5a040c06982ab19862be2155c103026f0a9401a410382060aac09b837512c104de09b8103820649a209bc1370557040c9d0414f8302158209bc78d060a3e2439482ab06a6333c45c814f135e0eec09b82bd0b6651f48e842bd935e04dc1dd878d06a622e4ad481ad02060af4ab78666860b0aac4c583bf06a6333c0a78283057a16cc18242bd8f1a0d4c45c95a9265606b40819009057a199a155d27f0207040c155879482071a7c1a9810301fe301403b410382061e34a6f80a485570aac081829f19bd0aae1a9829f05060e3c99581ad2bce0e344a381cd05550e3e3c8838d86a6525414f8282870f) (ReplayFast.packedGroup 6 0x440c2c384e713b2257c27f8181018602441af404f810e0aac081803520d200642c3802f009e27445f98240809f040c01a9103003200bc4c5804f13b2277c32f9084809f006408180352206026c4c580870b0e16d44599077009e31c41a98074809f040c00c8035010e161c01789e912ca268458f9313009e02c204dc02f0722037c4ec89df24ba261a043c019150a040c01a910301363d5c4dc9069005e270c4aa81810186268c5ab80868137040c01a90690b0e00bc4e189b7296a2602048c74725ca1c2423d4087820600d488189b909fe41a44db83a70b0e1d1c06f85b5132622cc45a810d2626216c83f8beb01321c0ca52847f0eb1006600c8087153e006404381030122579c03781371225024600c8a85010f27ac08189bf196e579c01a8b1080ef040c7ab8034803304f44a389eb020626fc04380770122006404d80bf13363d8c4d640bf820626bc39781970aae042a04dc073125502460399069162101de039936321b601dc495806f014e02440a3910f0502367203bc10300e6026c00c83ab21b601dc0848b11015a4d4c05e898b07821a6c7aa890b108202fc8f68974817f09844bb409b820641a414b806f1246533448c4087802e01cc8924077878a0eac99390db0e9a50a488791ef01c501d60818a2b295d01ce08182a10069005e08180170136006414c8073017e04f463d809b00ee040c00c8017046601d41e98087135d01ce05f8073071204f41db810301ba41b451540dd827a02fc04d807700e616240818019002e08cc03a83d3010e31a2039c0bf027a026c081801900ee005c119807507a6021c14b8073005e16c4af58949128a24e4161872f16ba24fa058c02f1365021e1d093b702820cec3bb81c528d101d604d81030032005c14c813d0162021c06e81030136006400b8297016204f4a2a8b4d00ea2d1a06ec1030136006400b829901ba040c04d8019002e0a5c2d8802f01fa041c1618962820f16240588107027a254c4ac8b7312bd041e04d81030032005c14b895481fb040c04d8019002e0a5c2d880b1027a00bca2a80fd058626c207ec103027a51540588b4d01ba03f40819455185e269a07ec09b027a040ca2a8019002e0a5c5a380b1802e040c04d8019046601dc14b83a1005e16c405887bf18b631748d440dd81fa01cc498813d0206026c00c8017052e01cc2d8802f28aa037416187bf284629f206ec073020604f4a2a802f01ba29e45a6858509ce044420140dd813601dc081801900e6005c1e682af067602c431e8a9d18a62a42058c74d0316064a04dc99d0206026c05885890b7222d440292771255026e00b809b020600d40588297020626fc1db87f6816301cc4a3409b8162026c017810320c224ba058c1d700e702c40398107133902c60398103017e0cb409e83b7158627ac039806f01ba047403980bf022a0edc1ed80b0822b0eac039806f01ba527c381922b005e04545bf40dd817e01cc06e810302f906ae43180e7a0ee340a06ec073017e0374196810307ce21ac430802f1716161c0ed40dd820600bc039806f01ba02fc1ed80e682fb0cb41c2942d005e489208ec3ab2456527a07ec29d002d03760178a3c817f26fc14d801681230e7467740878e962b02039c92b00e6005c0818035017e0a5c00b8103006a061c09e8091010e26fc4e989eb071618a48ed40918b6200bc3de8103006a445c2dc88b318ba024205fc017020600d414b8073002e040c01a8f5712c204f44df80fd13d501ce03983870137005c08182950069024600b907701363e344ce4073812201cc06e892a80e701cc49581030356005a039c02f0b621f04039813c8137040ca4840918206047414b801680e74d0415d93570206276c42888b320ee047400b8103046607ec1e69490802f262c09e809b002e024405f82b3038e0f240378153027a0f043a480a50576062408185a720d20e7487281f1138e4fec2b88f55120e243443085b90b7a15742c384d51b8625e4a00836104ba4c8200bc017012204f41e081c7014a040c34d8779120e20143e64017838e02fc01780d50122054c00b806f027a0f0405282bb0206169c1ce8dbf21ca07c434d88af0212029c2858779015a235c48680411a7e1ff44308f2b0b7a137403940bf812204f41e081c7014a040c34d8779121e1f6c5d389be8163276c2c181cd137d024609e809101370f0408195eb2b75024605f8091038e029408185cf12564e944ed4091817e161c09e81c7014a040c10e826d0b9e024404d80b10cf2249484f817d1241024608180bf038e029409e85cf0eaa024406e891f18da248a048c09118da273205fc23d038e06ec0178103046209ec05f8b1084f732dc4f541bb827a071c10e826d037608f604d892a837704f40dd823c84db00bc08180bf122e31d448f423d938231b44ea41bb8b524e44588870301ba06ec993421d827a071c052821d046300bc06a813d0b6213e45bc93f0843b026c48f82e5125107c61e485a7073a439c6df88af0811045607c811483b700bc08190651711075e0178aa0839b0e140e641c7838e258206ec10301b90736081918e838f040c8e9813c837703bc08a89da830b01bc0b5c02f125d04f601789ec81cf16c425440878206211401a402f820600bc09e816b00320a6409e808701ce0294888413d805e021c081813d003206ec081813d0032))) (q (ReplayFast.packedGroup 6 0x1eca39956121c2041204dc01927fa0eac3a683cd0b3a061c46a93ef15aa37ec04785090b8215fa04bd3fd03fe0d04ac78508812301bc7e98961012e01bc03985ab00320f342ce80910b961e242a384d50d1a25dc4f289db0b1a060a048c06f00e626fc04b801912ee279404d836506ce151c1da91c711ea41ec048409b8cc206042d5874f00320f342ce8187048a069c1f4809913b6040427f87090b1a1fd4a518469045e20d42bf409780de013c4f54091879a07fc1a0958f06320c6c0958c67217e06da039c295003101861c883e119521574168402f802e2c3200cc06f265a2674048802f00de0064043810f164900be0488061003200bc03780731fa6026c043810f012d026e2a3809a80c30064017806f00e63f4c5d680610eaa0aec39e83230122021c087872123d22d8c5a28afb19f6115a048c01900de00bc03084ff0122021a052d27d03860d8c9f3409181de16745d685ad055205bc3f0927d03861e341b1874509e24f9a043c59d0b5a458479d83e880c30064017806f00e616745d68fd30b5a1d5415d83a7241a440c18983e9001a04fc188806100c6021c048809701371e4c5bf40979696049c5bf40918eaa27b43c98200810f1cf439091e906463ea477f90230a9605dc46d82f91fad01ce0398075a48201d48fc40779716049c5a74075814605bc045916080e7490409d83d723f21d3c2ce85ad030e503c9ed9339012615fc9838eaf0a1100be4c5801900de167401789eb07564c9c01a921327ce424a017c06f003201cc017878d0e8a4c944f5407380de0064017878d1e5d00be017806f00323f4c039873d055a035403a8127135d01d64f789e900ea2cd2039c8cd13d500be00c806f175a26fa00cc96100e600bc00c89ed13161e4c03b910314ea25da03bc019005e01cc4f687930eaa08044ed407392c201bc2ce80190eaa0aec039924f09e6151c06986690e42276c96e89c90e12107470d407380de151c017806f0b3a00641da818113ca276c4c5879d09fe329c3f0824d01de47fc4bb402f92c200644df93a500de232c017839d0f6e077439e82bb0eaa1c84156807313be261c63789a880e7034c38492dd1c6900be0378019005e25544a7895f274a232c4ad896518e21e3c788402f931601bc00c89bf11964e94017906913ca27b44ed89770b1a0ae2017c39113ca27b492e89d28033262c4f5806f005e006415d8113006a1ec490992f321b64bdc04c865b13da274c4ed89770e9213fc97c883b12c2060487c402f93d600bc4c5404f8f4e013a017c01900de25841d5824507b601cc03b874903020eac122809907660e143c689e5256a241c48787db230600bc4bb90690f0a274a03bd54725ed01ce99383ab048a1d341ed82bb030e01cc03a934125ee013c19f40758f4e27b2039c3ab0e1a27b200cc9bf054e01bc4df82bb003201cc4f595490b4e36fc08090e7014e004c9d287b5261a250c98f93250cf612bc069854b02de05d49ab841f0c8e01ac0fa896100ea27246bd84df131101d60f68303135d01ce4df806f13d61ed48978ad480df005c4f040358f6241aa017c8370495006600c806f006a2e2c834839d2bce00bc3da931f03620ebc4bd8965131e27a416089b2806b0e7401a83cb028501be5b6801700320eac0378b67048a41a405390b5055101be00b882716c9013e86d92f326824bdc30085a9030e16ac99493570a1a1c8c9cc917522b2559200cc2bb00de013c00c4035919600d2027c2bb054e4e94027802f0f6a4c344a1912f0665013e8d1804e80df2db4979807300de044c4e1407381a601bc0398acb16422d8c5ad8b6b261203540c0869709fe162c2358f5f17d2112a039cf1f265101be00b89ba809f1ea456a4035802e2e0a017c0171709006600b89ef1196278a00bc02f002e110400c402f802e00640ec8947020600d40178f57009d00be00b801903b2251c039806f014a040c01a910320d200bc4c39105130900be081803520d2440c01780730b0e01d4a5a89cc80eb01bc081802f00e61d0c052402f80e601bc05280170032040c01a81d9005e252c881906913be445406f4073802e00640ec8947027a040ca218103006a00641ed910320d256a401785b1120e243444a88610b6a48048e8932729564642037c0170032040c01a81d307b600bc2d8895d1566259488190692b5252d44ac404f802e442c00cc019009e43a400b404f80e626fa00cc94705b6013c00c8283137e01d4495806f00ee0f2405281f127f60e4409e898b0b0e040c7aa890720fe1d7c32d84ef1ab6272203bd125002d01d61418077079202941c8807500de41a40f893fb010e02444c581031ea902462c38103120e243483f88610ebe16d432d84d50815021e017898f12f6098c4f440758b0e1d54017810300ea41a487380991832021c1708c190b0e040c9a24087805e288452888dd143101d6141816b123224a403a892280ef005c89a807700de074483490e7040e253203bc017226a0a0c3aa8919051e41a4893818500eb49741c8891a809f251c0438103003200d4881831320d2013c03b8097014a02f404880ef10f601d2048c3ef2c1d01d6017810313be261c65d89cc809f021c07f8103006a021c00c804f054a040c01a9069220600bc95e807513a2256412089cd0186241c4d3907f163e4b944cb4075820600d4834802f257a) (q (ReplayFast.packedGroup 6 0x35c79a43f797de1c04791438d8f92496c1c643f581a6034402f960287df001c20b435186a2210a1efc54706890f1e6c4902b0db6405a1b3c36713a50f064e989770cca27aa1dfc7a7212d0ef62769168877302743328492875f1bd447543a78c4a487a1a2d241017644a48fc8f8106890e5695287888727548c4f6438f80320aca1c6c4290c71044e2148112870f10a41ff437589be27221b3c4d713910d8621b89c886bf10c44e4424d885a2722125c43d1391030630a80c0840f093412541198892081a00bc65b002d037e08c80de80ef0edc03b419583aa06521aac45b06a9099e21b8266869b164456442638f2e514a083c10717b10136026826283eb05bc0fa41158bfa04520cbc19700dd069e0d3806e865729740374251869a09420cac32b03290d763d59564857f3a2c15f8da2823f003c08f435ba4061c9a12ac25512c50b1687782c50ecd0d6697f931686ab24ac2a391468603195c2bf411b82a60a6c96e811b119627b208dd3dd10261f54427892b060211f4673810f933a046c4ed402f821e00ba1a9c9bf069f0cb44ce433f831203f20ecc16302ba39020a4c05928a2461c0a44185964e06140ec41eb825e07aa19dc4e513910cce2449420862735fc7a181611d19078e4e481e32226311a188c59b00dd0c364e492291e610c26301918c860b10744e443039c4a3d2a17cc5ad00dd0b962a5806e85c313c403742dd87a60b6e8b8806e847b08f449542d983b637142418dc6839b119c0e689c885a70fd44e442d18f6a4c9455c42cda8b63d02161d38706b2201a10ec3391751069632d86b5043901d603a81a483c7078c1618e75087a39da161c43b08723a220b2c3fd02ca057451f42c1a5a638fa15fc48b091239d215ec46b16590ae6a6f8a6c856743044b040c1a42a0302155c59d22c20fa4a2f805706150a7ea448d9085332cec5c3870916f50a4e920805f23f1025604a8380851f024c28e428999c622b2141cb890e5e2d32140c28102b6055c72842819d46058471e427f95ca1e3c571427b82b6346a13ac5d92c3909b697f92ce84cf121410d8891022508be3a6822e84c7185c18642619302075449a425d82aa39c2126c16102b6392a125cd1f02aa34c207cc721238a3f1a07acb3b01ea03e2120ce8502c235da061c1d5018508f6a3a89be847319ec2e8423786722f72119cef51b1a055c74b42319b0a130c685422f8e9e025c029421d9e7e1adc7a542078b92380cab2420188a249ba0fdc1551d9507d62958b1283e30d8ca1a41cd839a35ec5ef8d6083d33aa469e81571cad078e6898d17086e34620edcfb31f8612146e44103820644820ecc6931655075e3ce827483a7177464941d195ba1e7457141cd9af6073421c842b1ae107366b284331fbd071e701922f2ac907161338fdc8377159c46741b7a66e144a0d8c5ab06de08cc11b91f30fc503e659d80f91525069e2cd8b48832f166c59c41938746091404791f9144649020c5c595187d061634a918481231e3c0484183892a375c5d1418187120754b06417d8f1e4d1a0b4c16925cd05de0e794db069d05ae2ea94c282cb0ff40b28c611a4105960b28e391c6d051e7cf8ec50a723eaa087c9f3154e1984569402f95562b3a00bc971261a005c0178663021d050e0978131157d05065ca8bf5173a055c60d413d975a01ba09bcd7f02b63baa08ecb19023a34f40b18d1a823b05940b38e56822b117c8c54017802e273a089c01709d5043e00b8b80821b1e345fb8079012d019e033805908cd042e2e484668213040c233410781921562082c1d5128d040e2a292d8820335140ab8e5c81ff43044b240fd937e03ae0e7896081cf16ac16e85ca81c7022c3f340df8b5a45c49b38ba081bb1f2c92040c3871231946c840b787aa1f8a047c59d271901861d8832700c101de8fd890f0fb6149a039c08f016d013e25392e280330064996806e803326740378019009e1e34039839d078e339c0bb83f080e7013c03b809b00de013c3c6807700e602c42a58019211e4bcc99390db26824bdc83580ef01321c0c32d89bf13da030c5608ad7159a0d5464d40c38e92276c4e989c909fe162c55240b1937e27b43cb89e480e701dc027878d003201cc04dc9eb137e1e4c4f64097812e026c3ce87931711026e5b4878f16dd025e5c38b8b01231e5c5b64077809e1e34037859d0032061c3a785ab07aa31e43f180790b96151c2a586a50d4601dc27b93e120d255240f993d10c8e126c23a9161020205d40bb81e9002501de00c806f0b3a16ac63c85cb0a9613dcaa485ab0e9e16740c393fd0682025c2bf849b08ea091404d801280e70f340c383ab25e64c9c9b1934125ee04043008723056e37ec11c8013243a51ca027c04f05360062027c019053a01bc00c8073009e01dc3aa87bb137e02440f18f2e80ef013c039806f137e01dc00c908f012302445728127158102464d78aed13d9013e037854700de16ac02780730b3a00644f589bf0162276c38489af12c20ec47ab80908163276c1da81810e8e1d3c0c384ff0e12163497288f510b611a42bf80eb0ba602464d789e512ee0c9c8bd407380de3f4c048854700e626fc0588add15ca2b5c97280bf81ce23d2058c9db13da0ed497288f520ee48943bc409b86ca51ca039c0730136436c4f5409b93d602440378af300324ff41a0809b015a) (ReplayFast.packedGroup 6 0x10fc15e89d2887f0a9c21f41b789fe06da21fc43f2181111607e892a887f006449581cf00de10e646589be8733451c80d437f9aaa356412684e086fb3f3c7db824d1f7d0cde7518ea7049a3a82180d2ef0d0d01d697e807484bf152c49541f980c607320e2c01b1355042e30e881a82131ebca2740958a96151cad34001855e0cdc1cc800102160252000c001193e0cdc1cc8eb300de12f43da82af078a1514a03820f2a51025603784bd0f5e000464f837f054e1ed404a82a1021201ba000c06f097a1ed415382af066e0e640008445012a042c15081098d0e25c4084410ba242575a084c5c9087d02569108438800301bc25e85c700de12f41538095052e0e6408d8337078a0abc3da87af09ca000406a8185021206242bc85730afa034c9808be6821312f415783c5066e0e641c0825f26ea4fe42e0857f22ea14847c540958732046c19b83c5055e0a9c03784bd0f6a1394000868712e200540e281f90442087c10794691a4a4534085810925b2147c2e180950601071615783c5097a1ebc19b8e0906fe071413a837c86ff085c3f78d24838b0abc1e284bd0f6a0cdc0e2837d863608543d1810a838b151487a400186fe0df400082e9038a1a1c4b8939517a1071613786010389139615080b8823701bc46589ed00de13941e1811b135e12f4153878d0f6a274c4f289eb0cbe322208dc06f265a24ac08d84e5827a258226cc1cf137d132626484d8814b16742d680a489c3354c7d68bef1f61137e2e4806e89a342b40e644cb8b323dd225cc61d090b006c323443f887e121480a91bb205112161b0824d201510fe7fa8fe106be3faa17dcd111cd6035c73441f9a7f21bca00dc2170035015626b8f24809b12146bf401b809a006c11384cb0bfe17f42fd86410c86015486692930efa09c427c81fd03f2137a0fecfaf1f7208a421f41f984521344201881f05f618640fc40558036190caf185ff0996089c2fe85fb0c860154416911d0452134202ac227099617f4321822903fa015425c41fd89c2353a02ac0551ade403402392670c2e13940fe405580aa48648d584e585e64f84201404d80de085c0264427884e3fca026c01b044e132c320864309ca013226fc4e10452353a268c07108020ccc94d84b99f5e3ee421fc0d71aad01362ff80710bfa17ec2f18ff31f4657f401481e7103e1ab421f84d1009a4a4c13881df1c06404a026c079017640f4069804d1c4510fe35685fb207e17e481b85d50bc645e481e86170c9601343e38e230de20bc482090132c02434200dc229042e190c7bb85c90c82175411386431eee13dc2cc85ff0bfa17e42fd84e509be0bc425c84e9003635b46bc8d5f1a963544014929b103e1ab446181df09de34c200dc43f1f6e3de47f38dd9003615ea21fc4f3003a035c0238fbf1f0a3cf421f929a89bf190411386431eee13942ff85fd0bf613e426f84e989d6366226fc4df09f63edc7bc8dd91c26006c27444fb803a035c70e8fbf1f0a3cf4274d29b104229c226fcd6d1af2357c6a58d0b1aa200a494d84df09d113e632195e289cb19044f284f90f3a1e3c4df84e513d913e62fc85fb17b627aa27ac75713d513ce7cf80d71aa113be13893d887eb16641fa84b98126022c25c44eba00a035c81244e99abe36546cc8d6d1a9601340148be289cf05c4901911889cb190424a829b2525138e8da91010971137e40f86ad09bd136626c8fea89c33e6406b8f9a890b12147f644df83be09c494944bf897e3d2226ecbdb09f5136680580d71af9135e69c80d71e65134e3d38bda89a3559405b92928997190426589e4899f34d436d8f228997190c1ba44c9899246ec36d8d6689933f848a48d72898f172421444bf9dde056c6c241a78e32069a25dc693159512be2c68b3c895734d41b08d3a895334641af8d148947394c72a824b1a1d124e251849322920d846ac44a39f5e355c3808fc08927354c1258fb089234524793448b9de2056c7a5448581ae45248064481a07a365482486db2bc6408223fc797146d11f6701922f2576431223dced71dc2035c695447188e246ec36d8d6c88e335e48a48fe686670ccc8078d8101ae3fba237d0292292361a236c3610e0235f2234d22f1c061e2a233cd770e023f9222fcd451e62035c79e44579b26407c06b9000812b02542bf4453a0323fdc06b8d8a880301c4aec80291ac50cce1998fe30db635a2199d14908010b665f78d3883b7076c19982d884f753b430441e983d209ec0b081551a5909ee13d8e42872b0e543c343fd87fa34e2225c15310ad111619b8399055e568c15390d30883085c692443d9e623d248dd8f3c88773cc47a883611e9110e664a90b91a4910a621484391e4e46ec79a443986c20d7c79144379e2e3c541268f1a886b16740374433860a133a218cfc1085f3ebc1268fb8885b09346aa43b98b2619cc45083b8885754ec9f7414d948a2f040a644299e663c941268f3e884f361406b9012884b052c9e983c90b5a4f6a20ec5ab0e9e16640c483d7017644a431295330afe1beca97872b0a121464a0784b88343125c0d0440d9e6a229479e440b89e601ba204c14b1bc510166b591bb1aed100e7f8901101ae360a1fecf3f0e023c921fbc3f707f910066ba91bb1b010ffe46c869d2a210ff669a8d3b049a34da1fdcf2d1e7209347a643f98dfa1ce21fbc3f71e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x176c702800d07fa11dc2a587650bee0acc0c3851d07d11826474857a8bef0cec2a584df0cb656442a980190bee0b362a5801909be0acc1668ea507fa3c3c0bc81752b663c62302ce7f049a39d2066c0fd019902462f880ff13ca0c1404890208bff54e41e290748be303fc34989e483bf17c48ec8249103e208c35688d103be1a5c94045218aa214822fdc2c713390cd60698185260237747068e07066a389a2fbc2b31e7d067e2be82b2804b00940cf41359cee04d473945f383de006c116418d8a6a063485d45ef93ca1e744f540dda68615fa037c0dd00dd08e611c806e87bf0f7c0374045808a01ba21cc43900dd132e265806e89a7134c0374109821201ba1fac3f500dd0296052806e80eb01d403745e5a1e201ba2f0cbdb00dd131e263806e812b0254037425f84be01ba1ffc3ff00dd0ef61de806e884b1094037441d883a01ba1dfc3bf00dd174e463806e8ba337dc03742d185a201ba1aac35500dd05260a4806e8b9f43cc03745cba52a01ba1aec35d00dd0aae155806e8b932fec0374119823201ba081c10300dd071e0e3806e8b8f370403741bb837601ba0d8c1b100dd060e0c1806e8327064c037408f811e01ba083c10700dd039e073806e806b00d40374087810e01ba05bc0b700dd171655c806e8b87232c03745c1a11e01ba2dfcdd900dd16f6660806e8b77331c03745b98e8a01ba2dbd56500dd15662ac806e8b6b1c3403745b38f9e01ba065c0cb00dd028e051806e8b631f8c037407980f201ba2d7cba300dd16b6512806e8b57240c03745a9979a01ba2d3cce700dd1696b01806e8b47250c03745a1a75601ba2cfd24d00dd16769d4806e8b374c7c0374599a65201ba2cbd32300dd163e986806e8b13492c0374587a49e01ba2c2d21300dd0916122806e890f121c0374583a5fa01ba2c0cce500dd15f67e9806e8af749f4037456da2c201ba2b5d23300dd0c2e185806e8ad347d40374567a3ee01ba2b2c76d00dd125624a806e8ac31704037455f8b7e01ba2a3c54700dd15762cb806e8ab71ec403745558f5601ba2a8c5ab00dd153e3d3806e8a9b1edc037454b8f6a01ba2a4c7af00dd13b6276806e8a8b172c037453f8b8e01ba29dc5c500dd14de2e1806e8a6b166403740778f2e01da291c06f2a22193446c452187aa10fa142c285255913c603785990c3a2f1482d86aa86e70dcc2788d8306c2362a278c701229240b21b9cff71ad6092c7f8427b86be2fbc6c141a9a38a1da206fc06f01be06a413d85c90a4201bc15387510e9e0a6ca9c80d5030a48cc1568cf684f701bc3a6854b0a8a1c840918857238a303a0d4c06f01be17243a8874f0352152c23185450892102c230845512560dcc25e923304f60ab45dc427b8e9e0ab4010816102b6304413d8c3086e70aec3a6874f012e13c463941a98e9a1d3c02981a900de17241b99305045d06a6153809a81bf037c15d81a900de172463980530892118422a84f1997e33748fe8cac83531d343a7809b00de037c2e483732609037e037856907d217241b98577003206a406f8545125613c40a595390a43014c3a6874f013513c603781a90a8a014c2b483e90a560dcc2bb80df0b921d343a7809b07e20894153822704fe04bc5cd8c210e02309a0d4c56903520fa4019801923ae4324a9e892b0e9a1c848e284f0824b15fc28e81248a3f01bc029878d2a81145e938806e8a273b5c7fb85391fbd144676a8edf049a3b9a19dc33b13a513ee405806e89f3151403744f19ffe3142275c0d71f75136e6988d4502ba357a13fc27f15b91336031910081bb03748fc433b86762792213c01b21a50af62388426847343bc15e823909ed0af63d882bc872f0e5c15389e4872f274c1cb878f261623d444290770e8e164c0bf846b09b61a4c863885b0a6a13321efc7a70b361d3c2d6818907bd06661da8198808b35e42a380452026092c238901b20a2568401b8dcd1f0a092c80d8399054625dc12486dd203d0e661ba89e4808b151c6bc85bf008a13c41cc84eb1fcd0e660a98701003a13e480d8fbf0036434c32390270c463e7c02388c0808b151c1cc90130b7e35e40228fbf09d63f9c27cc701044e406a022cd7900de151c0228e87073213e480943999af2092c1cc847089f301bc2df84eb1fce1c0480d801b04421ba410b8f8521a63e7c5d78bbb204d01166bc816f25b63b947f384710e020074809901b008a006c37487dd042e434c3568f9f24ce409a279cfbf12563cf4277c16702c605746bc8e872bf23b92275c04f0a6241447c28dcd203e09244bb8f3d101613ac01d816d1d0d13ae02790511f0a3734298901f049225dc4058f3d0b8a07c46168cbd197e010c20988bf0bb2125c812857f238a323c98281c3056513a614a818489cb1a4c810410b887e006c1ea90d302161e0a21fc01b10b90cae1eb832a819303244714439a4264e52219d3011be90ee64e984d5193a262a04ec9d5129202744bc40c5818a03de63c806e818b03dc00c892b087e0ee41da91a1131601bc27889d3102a1f5c20584d501890ee6037843901ed0af62cd888881ef0af4346806f0b561eac3c4836309e2274c15180f6818b0314235843281ef0a9c21f806f09e21eac26a80f709ca24d49c789670b2611acad583b910122634441859b1ef903de07b920489cb251c5748976857b262c03784d509e2) (ReplayFast.packedGroup 6 0xf7420f43ef8a8e167421083dd8baa0fba160c92b0a8e1f42135c53b0abe125c13581c504c3108420f800f2af906be95d8ed904963fac79484df200223a47018609245e071c70880031ff606bc3b9896483d307a47fa8d6717de3f820f4c2610e0209346b940b582a607a41608e57016a089473742c183d20b047548159044a3c72160c1e902c605541128ecc840711743a940b5925605740b38d0d016a13e4231845d04060f7416089d287bb02e4071857b0c51080e993808f238a1c8472340b59256059c0ae8d0d040638f42178e3f0a760f7405a91ff2a850f76495815d02ce34341018e3d0ada08a4202824d1c7600c4a01857b26d5080e495816702ba343402e91af1c92106c71f844d28be157c26f8e450ada367c72587830ee60f7410182a11385106e495815d02ce3434025841b06c20994202404b80ba00c4025442f86be46ec2028f091c75106e71d815d1c9d10160ec8e5484f7106c1148e8901c200c4a0184c31bb50906730824d1cbd04d612680e10c0a137c73e82251cd2393c10a8e6702ba38ec003800b001251440a482f3234a486473c86ad0d72231409a40e181c20d7c1b08e7281c33a048dd8e76818312a468b40af818202bc070802104820934225815d02c610ba120c2251f6a05740b18404818302bc01880e102a60904233918d255a178c001827b20221b041128fbd22320214771805b01823e7213dc0af048203841af802104f600c40ae91191dd9119e01080e1048214ac12480af02c609ec1af844b844a3ef213dc2251f910926742835f1d1d0906057803101c214ec26f91190042090429583051d0a0554771424182a600c4a01857b010a003c22c80030042013c3a988ef05c2528412086bf0da5090674d81551e0502be07080f5015e07d6233824d17de35aa07ac27b1aee092c80840af804202bc2958305048102be26f80210a62000c0578d77204e058435f89e51d0a0b8496d40af8a62000c828804f09be00845f78bb9176e366c6828d490d7e09240fa803b1a3a15b40aa81911a5e29a40578cd9089502be01d855f0a76125c170857f01ea078cac080ae83eb14c40018bef1b3622fc2098d970bc20b8449340e182a640642498d8b01ae1b6c7fb902d0a7600840ad81611de63a540fa852b0076038402788ee8927008426b8ef32bf23a540b1849289af00840ae8493844a3f32217cee32bf23a12202cedb2bf239ea19fc37106d20fc419f440383ca1a9a200d007204e035c6cd4333880610148a486db1fc90c4e5f7835f1a2d0b3680d824b1af10b262ae853525c509ae2ae855f0a320712130d01501ae361a094c311025108ce1198e5484b737b41268df0846739441268e4e8443188424241fd9ea235143808f3081bb037480d8fe70e0235e2085c10b012d078e2bc857703c507962db80b70ff507460e88ac6808b011406ec0dd049a2fbc6b641e38a3623b20e2c57f01bf0dac06f40dd9b1a035c7fc40d99dba46ec777407180da3dfc1258232809717349cb403f9e963d041af8f368067012c95d803300964464370833b23e2137c0e685f921a63b0c2428403047e38143aa876306661bc40e68221044e07f403881e5059217d441240338dc200cc2a582a10d0d00ce02592bb09be012c01986e1067618d4799803f1a72135c5f78f251e7e040cac885291d86121431180711e8a08fc3068f0f0bea4274179826a807f151c0b8959107fa3c942f684d680671b8402584df0066151c0b89591067603640e685f921a61214201803f1c0903662a3959102e242a42f690b91c0a0dcc01fc599033d00ce166892b0dc2012c26f833b007e20fc01c803300e24aec0e685f921a6071476184850806013411f84fb0c1a38143b18333052a17d437881e504c2207c3e3869113c900fe166892b000e1b8402585610a7e137c3c680530626036401f80dd0926058c0f140dd8f1a014c29f856112560cfc00495910a32037206cd32723fe1a1a01fc92b067e001c066850f04b600fcac886030a3215fc84e80d90c9e0f3c342868104ae32aa12dc0070016040c0e690a911a62e3406c83cf04b50c4e37082cd1256137c0e28ec3090a38142cc86e10676137c2748312859b08a402592bb005a484449586e109be089419d82cd085e058c30242cd9d12058c7e0404b8dc2012a0cfc019033e0ab2147c6051d110a2e1af8ed6826f15b414788e2809717dc2b0853f09be1e34029833b026e012c14581c51d8612147028599059a13a402641e58802079403842cda3e20a54a5f428b8c32073449585472b21012e09b833b0bee158426f865b0f1a484411484c70c7a1a1c28085990a9618e41458287038622dc07f82cd13a62794976804b158d18f690885f7026e08a419d84df052a18e60698bf9248215f4156873d0c374044816824d1fe104de19d85f709be04dc752861b0c6b4844316c2290851186e79984d71a723c945f792db1e7e394c0ab8354826f04dc49580190ac20704159854b0d0e04dc49580190ac2070415082b2826f0cec26f861b038a3b0c24282951c0a16640c281371dd608ac0ae8fc48c37054c2b081c10bee14fc26f878d00a6186430d862904d213ea314c2a10199186e34395430a96436c0664619839a4b6cac891f10282146400480dc85ef05d417b45f7a442158429f84df0f1a014c19d8609083e1fc493784212bc6)) (q (ReplayFast.packedGroup 6 0xa942a3803701da08240e9817902e2463410185d90baa160c10a873905970c7c0d142098dce045416c914681db10a436e84b501d9049e1538019054a0acc17c812705ee151418882f501360b2c10481cc85eb0bdc2a389db006e006415382b305f2049c17a89d305a60d9c7f942f78a8e276c01b8019054e0acc17c812705ea274c169857d054a1554373873d055a0bdc7f242f58a6a12d43708544824f006415382b30afa26bc17c8947137e0e242a382a520a2144c29a85830a8a27b439e82ad0f1a1b9c093886d01ea2674192921b05e90b6615381bb0a6a12dc2a286dd05f20b2615981d2854b578c210805d07de0bf41fe4249878e09245f7835f1b0109266ba824b201d00de2a380372b5a092415285830592015415380190566067c2be873d06650b261148036854b00dc1148037003202e4152815306aa092402a82d90566022c2be91f905910b6600c82b30afa028c164c73d055a0b62124d5e3006f00dc1f782c9049200dc17ec2a700320acc2be88550e7a0ab41b942c9840200da124c03707de113201bc54702a6092421482c9006e22fc20b90510b0e09d4010849f1e723ccc782844b02f205c40ba8f1709163944012c2fd0049127e12484290592161c2a38037082e09d401088bf0a72122c0b9817102de0c0c22584a31e7e3d149708d388493151c12482f7059200dc20b858704ea127c07a82a7033d127e00c8171054e0acc2bd82a3292d0bde00c81cd02e20a9c14582b30a7215f4920873d05ed092600c8249039a05c415382b30afa490439e82ad05ef144430d42498032147c2a382c9006e22fc20b92e320a2161c13a849f04920a9c2a282f90565092600c854d0ac20acc0cf818901ea40647c182f702f2092417685fb1f79144e3a98c232b22005428984898bc21222289d5910ea600542ad848985460f020d4d1c513a606a47a284891b71114e0c4834483eb07d422942d985ca1ba419941d388960b6202ac1d300a91446214819f0a220d7c8dd85128a233f941b0901888af0b941f784568a1f0b941f795e307f914266f089d28957184431b919700a1112e22586db04963cd2226c20107fb0ff422684aa85b33ccc16c8f3e89f73d247a8835f1e790a0627d82810a02055468a45019dc234a43808ed289f714e423d8bef049a349a12cc259082113ce6248c3d049a1c0462082011739138e21b823309c624aa277c4ef1f7d139618284e489d33bbc1b08ef488fb0be4978428b8a2211f41458ed289af135c73544e382b20cda26bce6d049a39a21bfc92b06fa13cc0ae8edd049a3bd20b2c3f702ca05840b1837e81c303840b18428899f2cbc75844cb806245fa264d4df220d12a62ac85bd0995124e01b803b0ad91246010848b0a720e64799448b9d463a9c1af8ea481b30364772447d86c246ec77042fb842a0bea237c49703890bee282953882cb059495d82fb07ee059c68c8d13049a3452145c28b0a2111b698081851c650e5e1cb89ec8627061477d430386060c4c7dc824b1f750c4e5f786db1f81030606083131d021b6c74440cf819e554c20940cfaaa646d406792ad09950c4e0608313049639fa07ac0f5205a362c36d9018851f0a1c16e40e181c20a3a233d2bb0399107627b94df0839115eaf18e0306e510b62168d52872f251c1cb89ea889b0ff4125849080e715740c3923523fe15fc01b8072889734ec1af8d36886335146a089271a7510be2af85190a5215748ce85e10ed64e041b48009268607121cac5510729106e21782cd859a106c36d8d8c885f40bc8098bef1b09106e1af82cc8607355c6aa835f1ab107a617c854482db05b421841d3899e46ec8a48d3682db05b48dd83611f7505b67d8835f1f59047659485ca8233101c2b44015802a046400184c9023a451c29a95a1006e4acc2a281578006005408c81570dce0e620abc3052015047618281af002a046400184c910b2151c7418f3702c224aa00ac003023200546b98d7d06be361a00ac01504961b6c80a4015a0522fbc8054003823200540d7800303d2055c08e81d31255047600a8411023a0c0c253881d060a05b46e5441181be14ec2af92db007614ac24b8043038a17647c54157860614ec2af801502a6058408e92db0a56129c24b815703890c0e79b8bef1e95074e29d855f0a8e104420985d90bae002400584770a12071208ece9317de3a0a001c11d0232137c22b86e9097212142138623000616dc15680b1067a17fa08ec5fd002a157c29d811d02a6151c1aa82e1092e12140e981c4823b037c42c8303023a0d52181c55f002a09fe8588552823b089c08e41af82320c146b941578076039447795b88233055caf181af09be09fc6c98e03000648bc08c92731b1d09fe95d8701091614ec26f83f30c12106c27b827f122a0c0c03184e284ff411c2ce85470bba175447481c7058a0c0c13f441b9c06000c26f904705c21b644e9892b2086046416985470ee6277a0d7d5e302ae11b4237415782ae06bc20d95e31c06000c9108fa525763bc4028883124160f7429592531d25106e0ab95e31fe910163578cb282af055c0d7cd67002a1fc41358d7d11d2342491784c51b1d055e12581af080a1fc400a826b07ba14ac745815725763ba2202c24b002a0b0413583ef24423e8447492bb1c0648bc70f8ee9000640c413b82ff143a11f451743dd8842) (q (ReplayFast.packedGroup 6 0xe940a7802104660a0c191811113b61e5c07d8b40824f039405b804d006e0434100926f0306025c2a385350032172c1059357024e0772105c037021a080429a854701ca02dc026809721de1264105817902ea087c173420b8b96157c1bb82b126ae0772101c3cd063e0cbc18e820b056e08e2100c25b0219060e00c804d05660c32086c547021a080c0c1410d8a8e013400c80e5006e14d42a282010aa2060c8c6921b06120acc86682750bc2008408684ce830708041728019028f08a402682b3085103960268037010603940a383110a6a14ec19d813b0afa490439e819f012e41020a7c04d0565051e100817902ea151c072807b0106013401b814f031206b417c857d2482070c39e819f06da0d8c0a380970ed6060c06a820f0c624d5c11182e6841f151401b81dda1de1dac27b82390dee0afa0c1c211041a0b9c9ab41479d363f6c781902701b608a447b824d212a401c0a38c012319053e09d80e4827f109c25c85b6827701341c740e581ca15f492081a281cb020c9378083006e151c114813b01ca16dc0c188df2602053a072c13b01060394114855f0a7600dc026817902ea151c03d807f027e4f84a69918d0552087c0ee8f4f048e1e241b182090e461dac8e283fa841317742839189002611d427b41dd990a094c1d0836d06ee0e5209fc13b01ca157c1e8813f2a21060e949918c827f05e403d807f0106013401b82a9042a237c18c82b5133213da09dc08301ca08a429d81750a8e013401b813b0e7a09d48c6830d012e0aa41d48237158a1daa09dc179042a0b2a072c083040218b42a3804d006e080c8c6921b061214d494985e10a8a034c2a8809708d9029602a822107f9013613882e50a8e00dc052857d0b4a16841e4813f027605c40c180e50f1a137c29f805303ba0cec06a94bf11d2104c02641dd85f206249fd857f233e55fc2ec85dd090a52fc20b81cc81cb00dc2a382e504e202942d283c90b420be40c482dd06920fc4150836b01ca14d49fd857f297e467c2ec8f47082e0fd2072c037014a0a8416e82e50b4a05c434389710029029616e8349003209c41728547006e02943a785510a9212542d7859702121c848e283690736077429d82092a66060c3fd857f233e4c1c17d80e502f50826343897101724e546ea41dd8a8a14d419d868712e240ca052c209014a0b741a4827105ca151c01b81dd090a12e422086232aee471412a84df054a061481c41dd841202941a4825109be095410781dc84a309c401b82a501aa034c0c2825083bb08241a480a503ba0cbc0b7827107b600dc0a982908413029416e82710a8e00dc297827521ea0a94069818505c2137c25e91c51c5e082482942e181a60942052c2ad05c209c401b80a485c309c406942dd84e200dc2cd85c901a6159415680a58e7a03540c280a485b3115c07a404d830a013215fc55f09320712155cf4d1e722fbc21842a5806e0b941cc427184e20c52148c0d50669096e01b84f684ab0f1418d836503b909469808e2084134c2412a878f13c903160c28df2814b4c04718409d8a8227aa043c05f13c901b627b805f85c2102c02f806d09be021c37486e3002a027406e8b8f091102760628c2b0dc60a9c29d84df01be102c01b809b053a08242a94087818a102c95d860880bf031404e805f053a021a02fc25100be0a74a5f405f84a200dc062809d01be0be40c482e100be0a8c052405f886a017c511813711e5094601b80c5013a10d417c82e10af6264416d83cf0546336a0e0c2ab005a57e4a01857a813b102c01b809d053a2fe406282f9006e102c0e082db079e2ec204ec6eb018a30ac37182e10816037c29d89d3002a0a9c01b8553053a0a8c05c89770cca082404d809d1a0d082617c818921de17841b1830b290214920f7c2f922fd076e281855283530ddc1b48c4f05de4712062c29d006e24ac0628961054e1362062c961018a27b417083b8829f096c6f5412182b6055468e41199a5e058472440ed81aa0a3416e40a3806e24aa03ac583054601d405186cf06b9028e03a82a526f615542a892d50e7e1b3ca8840758c8a028c2aa80f700ea034c0d48037125603b4394859f19c64c0420440ed854e26fc051840b0aaa00dc49580750dda1a3427c80f701da2b5c4c38291039e0d42076c961025e073c1da947c814701d416c8555054e154427c80f7006e08f41ff80ed02321ca449589d306a617944ed896109fe04bc85588a3103257345b6814f130101d692082a30dae03dc8e5840b0aaa1bb40a6807505b206a4153869d0aa213e401b91f92a5e52fc12f85830b32028c1288121075a0ffc15d820903de0e9c17a89d303b6058c15f93951b42120c6d242f5a72a36c46da8daf23fa36b20d4c1a905b3102c15182d90b0602e20d4c40b03520b6621a858685a747a4148914483530a942c181a8854b15442b341a988160a9c27c8037054a03b419c830f24821c8422281a8854b00dc49582a3054e4e5405184450296338c6d440a3806e49049e980a2841307bc53085f2836f16442c589dc806f0b9401b84d505c200642a384df0a76274c4a389db02fe164c23584ff05a606dc2c281b5087202e45e3848e836f274c4ed82d309fe11ac4a3859302fe27ac3a39337036e123c43f8893238a4e54246851519b21d5c0c88f30824f0acc27940ed8aaa167a01bc1270032) (ReplayFast.packedGroup 6 0x3940e680cf00b20a2c022800703de015c2148305251e0302067c045039a4a7449581cd01c2033a072c15d019f08940b640cb808a073449580cb09ce2a2414540cb808a154c2ae81e88183385c70a83611c1d02a6202921880eb01d42aa80e680ff0ab403f409f808a24aa04ac1c91281024612280cc80ff048408c407b8bd608ea027c601075d0116022804f01f60b94026807b00fe137c2a78091033e02542be873d257603d204ac04d008a01fc17280fb009e01ec26f809102de4c9c1594091a576074a03fc07b008a0c4402780fb05ca01fc2a282f9257604ec0e9407f80f6011402782e501f6151c048809f00fe025409d409f8abe0c44298919d092e078c2f040958a8e0b940278045012215f404f92bb00f603ec04a807e813f06241888f810e7a4f84a6982bf09a60ebc05d409580f6013407d82e52252067c0fa40918abe01ec027804506220b9401b804d045e03ec2a381b500fe04ec2be845325760ab439e81f480ff4aec1fb407b80f6157c02282e5006e12142ee83110036151c03f82c5009e467c31184b9009a08bc27b9097031a0afc0c4837106f642dc646407b80fe0b9401b84850c46109c25c80450622013c0b98547009a01ec2a28c2d2b420be415480071636033c1e686ee80ff00dc1728045044212e4026804f02de4c9c2a384df00f65684003807f0afa033c159839926dd01fe1728037008a019415682e5006e137c213804500ca12e49128399207501ee01b82e5008a01941108427009a03ec052819f066501962a7813e808b013c1728547009a00dc02287bb00ca01ec03f84b9084e56849e28b1a80ff013c02284df05ca151c01b80fb02e601343dd806500f64aec828822d03a601fc8fc813a80ff0a1c883809e80f700dc172804509be03ec052804d0f76006403d84b9084e4f14159407b809e0b9402284df01f6119a032c04d009e0b9401b80450f7615841e8843f01f6137c00c857d25760b22022c03700f60b9427b807b0abe14ec03f804f01f60b942a3804d006e02440228497012a0194054809701ca04ec0c4857d051e0714852820c8153025402780a9062e167a054c0370a8e011403d8127009e0b94828809500ca125c2af853b02de132409d8151035203a40e240958a8e0b9402290510122013c0b980fb04590116048807b0abe01fc07d82e5009a00dc1fb80450276025c2be83d70571024603d804d0abe01fc02780fb05ca151c01b8485084e006c09f810b0bba188c048845f033e1002048c55f0a765684086800726f101ee03f804f02e605bc07d82e50a8e013401b807b0a6a15142a882f9012e106c15e848509724144abb801901220bb4054407b80fe03ec1728547009a00dc03d813f228e025c15e407b80fe013c0b9816f01f60b942a381cd0182025403d407f809e0b9495d407b86061c849248248809f0b9401b804f084e12e4026807b00fe00640cf80cb031217c467a40cb809a01fc03d819f00320b9401b804f090a1774110801b084e03ec2a380cb0a76137c2af84f7021a1004085814f212e2f24154410d992611ba065c04d00fe01ec0cf82e5006e013c110842701f60ccc42c80ca80ff043403dc04f05ca00dc07d807b027e1e3403f80cb844e05ea027c0fb05ca151c0268037022214ec26f804f019604540b884f7083e09840e385dd0baa0afc162809703f905c65ce8c490e0230f208ac2e507dd032e027811109be03ec1728547006e0fdc298801501ca04540658127028f13d4155412789be181c38e90f503c903960728d44822b0b942a385310abe137c29d804d006e025c27b919d09ba179424b85792115013e02681110abe03ec172813b0afa49042bd8bc90386067c39e88e906c60dbc0fa82e50a8e013401b90510a62013c13782a882230b9407d85470222074c1ee83fc8223044409d857d2485044602682e501f604340cf82d8821b490409d40fb82e20092072cf5117de3cf2041c02500f6020c2a382e500fe05ec1a380a90a9e166406581c708bd02a617285470e4247147ae8d4109be143c7a286db1e7101fe172803700fd020e3c6807b004a00dc1728399006e151c17281c7027e0c141fb8f330a62103203dc04d006e02c4012803700f605ec172807f80fe137c052850f10b2074a03fc2e518b6351403f84110b7e117c38095e31ea101fe1728037014a3d242878859059901ee1a081a2807f0e4c4a3402585ca49bc03c84df00fe00640a382e524de013400c807909be05e40ba854700fe045490d83090566122c03d926f022a00dc0268019056600fc8288153019e001401280211ee627940d283751e85009629c8e511e2e009479c407f85f22f240268037055201fc17c857b00ae2f2406880a905f22f24026803700fe070c920807901ca19fc3dd407f85f2070c2bd80790032038c07d8083006601fa07dc2f91792013401b82a881cb013401b82a900ff087c0f8407981ca01e417c8bc880f30b9408680df01ca080407d85470abe04ec03c807f231a04449f0407f806e37f407286a30c4a109c2af81750a8e037c2798535006e01fc03d811127c2082439f40798a8e01e439e8111967e4ff4983818c81f708a407280b7021a49bc0268019006e151c07d918d2436116486684dd012e0244267802081f705e40ba854701ca02dc086820124de14d40268019006e060c04b8203024e)))) (q (q (ReplayFast.packedGroup 6 0x3b7415d91fc803b011449580231dde3ac401484631a62059c76884491dca012400f8edd003a081c27c80271dea048c15d82df1d8201ec41087c88053008c0368eee804f008c777805f08c213da011c02700460c1477240238046009caf14023804e008c76e8ef504960d7c6988ee5006201740228084804f008c00f8edc8047009c01183f309aa452406c82651a61009e011844f1dca130477e802707e613542618de70daa0a342784027808e008c232804b008d008e011804709aa13a422880231dea3b9430985090d66009c2118daa8047008c01480268047135427484791dea0fcc6d585cf0046086c133847510e221d435d87ed1dfa011427c802b008200ec6f3808901421f14027818f29da392a027c0f101e6249201dc05703f100ae03e8ee5098646946f340299dea1aec77e86c11df209a401480b300fa3e4c77284c31bcd00a677a86c11df21acc35d8efd04d200ec25084d509d214d423c864d0bd20fcc6198c3500321ac4015868329a252747808ec10052537443c87d31966079c72582bb219a1544092402b89aa16e477a86c11df21acc35d8efd04d200ec326867b2682013ca778de709863b94313840310f9009e26a84e907e60164013806901c616e4a77402780b23bd42f484d509d20fcc23c8113111e43b41c380271c96135401580699bce130c2288ee4805700ac02b808b29de16a4068405989aa13a477a8d31008e007423c91771122044a023cd31003a45241f984d513a6120c77c85090d66016477a81cd0bd21e8c7628615008e0e3202cc44f0d923b942608efc8097135402c804b1dba08a4274405989aa3b9406c835f1e123bd201dc3010171007e022845d1d6224ac22d8ef508863b9422a8eef09f20114698820702ce00ec768801f0a6a101c26185451bce0be402c84d1232a04ca02cceef25663be436091b31d820b7c0dc401f82061064760860323661b0477c40159a6230cc22487011dba005413582c1040e3ac200ac045089209643808edc801f14a478387ef0c56032a005c187094e09142b683a30342093a004c007008a154c294822f00161e340078009085e0054066871f03a204bc00f84e7028d007e75389271d59005602285530f1a08bc2af8009085e033438f81d1012e04bc00f8015094a180c89886810a46534c2db401f88b2139c754400f808a002c3c680e70161002e00580450aa608bc003852b0a32003c06680170ac20c141cc9012802f48d40c384ad00e5003e005801709f615840074017988231241af8c44801f01142a9855d00161514003822f03a6139c0188085001a003c245852b0a521464a9584912806021402d8f7307323ccc7878e531bde36cc7a180db003e022413b9254801f01142a9855d0a320cec20a8f49188a175c2b091be801701142a9822f000e157c26f8009019a316c85884f68013157c2958519030e42c4039400780b201142a984df01760a8400383f7044a087c004953d0a5a033c00795fb030e5422004c00700b20fdc1128437008a24ac14d855f046605640058336800f0164022892b0536030415080df0abe14ec02f8007044a0fac1a1833d0012005c67e93fb09ed005e022892b00b2137c29d85530296005c2ba853300d216c403f40698dea15aa00bc04500b224ac00b80df0abe14ec2bf81db050215ac05740178312052c0a04009808a24ac02c80df0abe14ec2a980090a3a33f40c3835b19c62e642808bef08f5002602285530a5a168c02c805f01c2005400484870936005a004c059008a154c29685a301c2005449580870d7e017c4b8888b27f6338c23d400780b20114495829b01820a8406f84df0abe154c02f833f000e0594296851d0b460024034816701c206bc35f89e481c3017c24c868680d31384380842c801300246ac84eb09c100264958167060a35c2003c059008a24ac26f833f05420a6c2af8553043e033c0038009001701a488c84e7079e52f2004c1d903f6135a003c059008a154c150892b09be0cfc10f80cf0b4e0a6c0708007008a01642a9892b09be0cfc06780850012002c07484d702aa039476440e982c605740728e3c81c301640228553054224ac26f833f043e033c2d3829b049a038404280e902c604d42f5824081d301640228085001600242a9892b09be0cfc06784d702aa3b1c072c0d1029103864958007800e07bc9b540cf81be137c2af80452a7a00b4296851d2bf6453c243811e8183137c06e830d044a0df4277816302ba0394a9e95f900ae16949808de68177016426f80bb01ba0c3411280cf01820382072ce7d049a3a5a070c045019a137c02f80ed01c229342728a5481c30c1427740c180b2137c18680dd008a070406040cf80b2137c06e8225061a011407280c189ce0dfa05dc0450aa6016402f80cf07ee030405d80e101cb137c02f841d23f102ee26f853b008a017c93c80cd017647e46628654819f016426f855f008a017c11280cf01ca07bc004800b000e00b4271806902920f3c8d287890161039602c8225019e10dc10a80450aa6139c07283371256137c022805f025e05640e882331172047ca9e40e5886e037c26f855f008a017c0c393b324f2090c04b84e30a0a544428e91590489033e26f80450aa6017c06780cd24f2038649584d903a1033e26f804503de00240038bed0183017c0584059839a10a406780590516) (q (ReplayFast.packedGroup 6 0x25c95785cb0d0a0ef49ab401b85f20a1c0694011a612035406980c4801b15444f6400b801a002c192800f125604bc017400d8016154c005801b001a156ca41801119e5003600d800d0dc2010c00d800d0042017c12f864505f21b3c112829d01a600ac01193011c6500ae17c80d30055008e17c84c1098a342c70e816102b6110c6ef800300ce4772010c05f05f23d24367829d1eb2034c13e401b801a154400d800b0ac2157c020856f0d0e1ac404b832505f200840a5833900450086006801b0ac2157c020816b0aa23d1c39c91090d0e025c17c800300663d6401081eb125500ce2a88097064a24ac4f2812f007600f481e40218ac2000c2af82f90aa2158c0108289099e07fc01990c480770be42a889e5007612ea020c551012e0be48348509088a3d2200dc561001a002c17c855129064d0486d834b296650a49ab919522123c1ca569546801b003417c814b06721544005800d0036010404b856105f2480c1928023a3ae145c1c1892b0e420be416980231eb90106005800d00360be4901814b16120c9419c829d04be1c848eb851707060b4c0118432806b24ac011c2f901f9006ea3d94b2801b1584006400f85f22582006c00d09da158c2b784b7014e12c400582f90aa24bdc221845b08ba003c14e86ed04be084c06981bd00d6561466b809b0006006c097815b228a3d72007c5630ade13b4258845d00160be42a88097000624ac011812f206a338c19c91451b32056c7ae400d8abe003419c892b001615442b182270426003c14e82a30ac21bb40de8781165210ac1f4400f844a1544284856125ee003a006c92b05f215442b985710ac60d2c04783a305ae51ec08b8245001a335c046928307b2089414e85090f76003e04b84be801b0be42a8800d29d20a541ec80408017089417c8551006a15842af84f90016011c701800f008649e406681d3084e0c1419883671e65011e02380350ac213e4005855f05f21544024809b09f249e406681d300aa0864294811c809313e42af856105f21e8caf18b29008649e42e580cd0a520ff2023c0350ac213e40058551069622e404d4035844e00d2021c551013500d602182f90aa215842af84f92576074c004841b019a00d404d404385f2480c2a885610abe13e495d80cb082a47c420d85d50bae2f9404d40418ae615c409c403d8a1241a44df803b85f215440e7896500ee253201cc03919c6005201cc04d02961cf4153829b01aa0c4a019c4cd00c6110c8da84b2806300cc0ab402f937e251c0c089da805b26fc0e7892a805307841834025825e066200dc2311af10016002801b004a24aa005c2250035001600d822502a600a400580050036000c017802d23320df40ae830c805f000c017815902ba3972017c25d1e4100a6114801a8017006c012892b003600940028003005205540ae802f0456001c02e929f001500be7388fb71f964a748dd805d09dd00a621e843b00ba08ac94f8f2102b23972005ce7d1d220d8474b4005803601e400d8225040a006c018808500b6500c22380290016000c002921b05da00bc392813100723a1c1af827a807305647df8fd901523e5a017c3051d0e3efc163891a80574c047114029843e006a005c01b08b2017c0188003008a486c2af844704b21784265800b12563ae400480b5025e0a84017400b808a157c12c80530006129c005801d17a6305462d819102aa244a00ec55f008a09fa00dc01d008a00a4022892b003a017c001801b00720884213845f0802056c29c8d7880370074011802b0baa177400186330076037426d86270c5e18ac9448d951aa2366c00d8d988057007402f84850056107c06e403b8e02056c2df40399b1a056c7a8402b803a0114014c2591256008e00182070201007600e80230c66107c20d4027808a154a00dc60f0bce0bfc3788051095620b4417801b24e9008e00e863308360114001860d0baa189c317862b0b6e008c380824b1fe640f47d1904112ae007c038903f00a229542f386f1105a12ac3479274804718cc20d862b0c5e189c6c28d951aa2366c1b086bb1ada007c6cc85e70955007e0229250803b00746c28d8d003e00746c6809f1b0a107c2388859044e057a00fc61d0c4236542608d78803b007481795e3060a404a00ec01d003e0af4110862122920bc470984c50daa400a00fc00307321b6caf186d52042216474382171f3e185c11392531f7e1f743569244803b106c474922f1c521314240401b91561a3c3994015809a24aa001c0231dde017c00e84ed002a3bd400182211dc9000e00a8ef500463bbc00e84ed08f2017c6198c35003e34c406b801b1dba157c96688b1094a12e40218dab0c46000c77e803d1d8a077c760401f802a08a477a401580463bbc00e84ed186630d4022855f1d620054772824d17de3b74698921b0062129400580432162132c78085e1019a182c8e283432bf500560118eef003a13b49378014803b008c7778029004e3bd402f8c33186a011427c855f0a76118c4958eb11a62081c0b38ed1003a3b0416f80392a76049423b934322a2143477c85e11dfa3c0435a8298803b0074022892b00463bbc758802908c6081c00f8edd09f2017c015953b007630a411f93e91b56436c8ec8abc8077008c7778029004e3bd42248ee5003e3b7488e889e805700a40118eef004e3bd42248ee5003e) (ReplayFast.packedGroup 6 0x2400f809f09f206fc2d58005005a068a002c00b07b602c40cb8005069e251c09583e710ce2004063899c805b002401084f90e9a137c019802d0452131a00fc00b000613e43a68189029a0194003840f003e0a142694021801627ac010897720d2251c2ca8045125600742f780250cb600c4665899c80631654022892b07b6087411e89af076204c4194947f17fe1c0c0554025801627949cf89010fb618ec0cd40218016000c00e85ef0012062402289e5225627b44f5874f07ae198401089db09f205341cc843f060a001c20790b1050a402a010c00b13ca198449583db095e396c11e834f11fe171c3ec94f28013002c0108045003a27944958961039e00240128977077e0a544f581d7131500260058961003a011449581cf00120ed427c89db04e61ca4010878d0bde425c05b80308013002c00e8961008a24ac0e7802107b600d43c685ef212e04fc01880b71c06002201ac961003a01144958035004a25da01ac0030016258400e80451256073c01083db13ca0efc4f581d713160f5421f8469001100860058045003a0f6c4f280b1125627b44b09225039e3e1c895801325b9007601089bf006a000c00585af0e6e15243a783c50a6a1624276841f087e54e40038369003900d600589ed13ca00d44b085c9027a00ec4f58947054225dc43788f520ee4ad418a4035801627944f68693006e4c5c4858841006a41a44bb8b51062900d600589e513da1a4c01b9317121a205c0d6804d006a0a6c9754037801606b44f289ed006e00ec2e98977291a0c52019c0030312103c28c849d0951008601989bf009a14d44f6874f0b5e00e40c485a50b12453421284ed003a008400340398b86251c2b289eb135e0134495896119c600e409684f913b500e600185490b8616bc39489610776013401a91570d1a06cc40a88130fae1f5401c403b801601044f24033806600ec4df40418f1e27aa01ec00319f900ee2d2804d0536109201cc00b07320c141758542806f002c001877113ca1e3c02280b113d60b4401ad36b125500ce3b8800d137d00c60058234805f0fb416780c6804b073c012402d80160292015c5df080500a60e59192804713b4040402181ee148200bc4ed0d6100561888cc480270a544bb40118006061c1e7946708fa0b6c0a280ad026d003e00185190a56005a005c011135e0a9c4df800b054e003c04d8013006e0084066801513da028c1db894712c2062c464899d20f60874a47897680430a9c4df8003006e0054009805f086a161c4f685450f1a24ac4b081cf0042276c2c683e3133a0ce462a83a3055e262c1228cc90132510438190d705d200a44bb4021a7661c3c4ce4013801e27b415389bf0006002c153800f01360f3c16d80bd038604ac00a801300460edc01b892b13b6251c0b487290041008e009800b054e003c04d80150b8e028c4ed93471339004e00183b700160a9c007809b079e0b6c05e81c3028a04aca338189002a017c01b855d09f2151428f83051256004c97387290042251c2e881c1026e02b41e08030804307542ca8c3f133a0ce410e8c1d226e25dc13c898a8027000c2ae8907121241dc402907f10021f5429e84fd0aae15fca2080930e06004c010894703aa51b4063948f01de267411b89768043124c3614015801627aa008c2a705e6002c01b823d137e24ac00782ad0262026c0d189ed02d207544ed8947001e1cf401b84f927660c141a58fbd25763b3a007c05f006e01d2005c00300be0c442ad85448007002c00182f9002a4dac005839d001e1584a9c400380160a9c001400f80160be42a8800d855a00e2001c9e5001a00843c7800b05f20134001814b001e14dc008402185f2000c09589e5001a522c4b0400f8006008400582f9009a052c4f2800d0ac2003c3c7801193d60e7ca9c400f9e92002c02682f9161237e47ac81f709863cf2001c9e50016005417c85610abe2a240058ea500061af4755829b0b59002e17c855100222b94005802300560e24007906e80170044005803705f22b72015c2f900222b1a011c00b05f2004400c8a5e8023002c17c8019056600442a8800b006e008c0c280b1262e243440b92d08023008c17c800b0032154407f80370021008e2a889ed0016006401b800f137e2794011886304c600ac14a8a68805726fc005803713ca003c3cb802310c6464a011c00f001600dc4f283c320f606cc0958082801f002c17c813a8017002c007800d0aa200d449589bf053a262c83c8379013616144bb400b801600340078023006a006ea2a89ae80170034007800b00464a5c4868817005a507c495400b801e003400582f90aa21ca400d87a3063e04ac58a82b506360f340c2930101620d6200dc01b025600340078021004600b4a1340238aa202c2010c5512449006e394801b00160be42a8933501aa061498080210a723862010c2f90aa203540c293011bc9006e17c80d3050e006c00582f916120c7c17c80d3053a006c17c8b09017a0034007800b0aa20084a728817121a008c0158a4d02860a0cb128ece8057003c00683c30f2e5384349877a804715447ca8f870d260a0a010c00d001e0be44f284d908fe2fc4136401b85f22c24aa980d3017a0034007800b0aa21ca439e8275079a0a7400d91df0a0a51a41fc861f052a07cca1e88b7299200840488f948043176c2a8856f0f1a))) (q (ReplayFast.packedGroup 5 0x2c44f6800713b6002400c892b0e1e073c4ce91d50035003e00389db0012069c4ce800f12c2004400c83ab125616d40bb89ae8023005c007c00b0012001c4ed81a70a9e00144e989e5002a011446689771256251c331834f03aa0b0a003c00b003e003c00289d313ca001c0088019125603ac14a801c800f002c1ed800f003e27944b0894713da02c40038d02803f003c00f8017813e00240758017003a0ea42d9401f801200641d5892b0b6603ac00ec00b000a274c4f282e312c1003e001850b00121d3418880050312003c2a78344802f002c00289d313ca251c4298976801f003c4958017001600241ed83ab13da02c42dd94a9135d005e005802c802327b49988976801f002c00289d30b16002400c83df0afa251c4d789ed244a05fc2358aee8013027c00589eb13ca1e7400289d30a8224043ed800901d618ec4b0898b2552004a004c00f13b6002c4f2800513a627ac3ce865f001207545cb802520cd002600493b3128d00264ce800b13ca00144e989eb0a8223fc3ec879d0cbe0cb4008801713da00244a3401783aa36ea004c9010fb601bc00491f9052625dc1d98c5f13160264064401180160cb44f2800513a6150448087db0f3a0e2c1db83e0801f002c00289d313ca003c6c8880d12020272007c947001e27b4005800513a627944f580bf0a81003e00589e513d61e740078357076a25840c9899d069e3ad2007c00b000a274c4f2838b0f3a150448087db001203ac1f2400980de064c4bb834f0a4d001e48787db00510016001800b003a0f6c29a8009000a001c007802120d2009c27685450f761704154400f800a007404f81d5128e002c00e83db09f208bc04f80070162002402293b30022003c0e0834f0e7a0ab41a58d5d1fb63ed426f91491f91001e001800b00121d3c1eb801f002e13e4007814d087e001a00bc00b003a002400f806f12ee23342f7819307ae1d3c0228535238a005c01e84730046247449680611235008e005804507b60d2c39091c513ca17bc8fc834f1fb2137c32a80f9278a3f549f086b70d063f4200bc00307ae011434593db00de23341499241028a041c013814d015a005c24984ed004611cc2b4832103750086082809e803f007404f8105000b0114495801d00120014010801f0a9e0cac1df9129119a276c4bb834f128e2674061819506ae26bc4258b010e061782016c9ed13ca251c14f8d02803f002c0108009003a27940d183cf0b5600fa002c00b000600843a68009031200744f284f9013e007c00285250e320d3c0d183cf0022251c0e193fb02560a544bb8305225600bc4d040058012008400f8005079e068a002c01d0042) (q (ReplayFast.packedGroup 4 0x13e4003804d0012001400680010022163c2d1839f0b0219bc33e93570e460a5c12b912f025200ac0f692b710ae048c603400d800e00243b8800d0b92003a001c003000a001c008806d0b890046005800700121dc400289d313ca003c285839713d6169c087839124ba0c52007c00b000a001c026892b00121dc44f2839713d6276c08d817d133900264f68011000a001c00780090b861594026892b13d6251c4b089db025a26ba008c00513a6001c2b2800f036e002423585c30a92013449584bd238a215c3908123181a302c72c882b012a2b5a007c55d09f201b42c440098006002c00488871102001c14985a50b4206242a491570b5e18942e1856507961d3c00289d313ca27ac1a68099272a0e6c14b81b102121caca5f952f07020c3c13782d510e500260058003000e15248ab80050b4202f434689d3184a2792003c9bf0016001c4ed8011133a0024a73865b001e27b41db83db016200144e98c8913c900460058013135e0c9c1c2801107b6003c05889ed13ca00541e9898b0356460a00ac00b0006004400989af07b6003c05889ed033a070a009c00b0022003c4f683b707b602c4004800513a615f41e7892b0b561ffc4a340118016003c4f689e507b6258400882b3128e0e24648898b000a274c0588a150025004600583db001e) (ReplayFast.packedGroup 1 0x2c4f2800513a600243b8800700021e342a5839713d604f408d865f0b2225844ce8391244a4aaa000c00b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37154 : (runProg 6 (evenMask 217) (s37154,get4 s37154 0) p37154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h60 h72 h80 h84 h88 h103 h107 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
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
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u43 := (R (R (R (R (R Z4891 u8 8) u60 60) u72 72) u107 107) u124 124)
  have u47 := (R u45 (R u43 (R u39 Z2393 39) 43) 45)
  have good : Claims4 f s37154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z7762,(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z4926,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1736 u33 33),Z6212,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2553 113),Z7086,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3672,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1177 88),Z5141,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨Z2781,Z7259,Z2781,Z2781⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨Z1383,Z5463,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2095 43) 45),Z6709,(R u45 (R u43 Z2095 43) 45),(R u45 (R u43 Z2095 43) 45)⟩,⟨Z2942,Z7396,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4815 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6860,Z2329,Z2329⟩,⟨Z3254,Z7536,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7793,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4978,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R (R (R Z1813 u97 97) u103 103) u107 107),Z6256,(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z1813 u97 97) u103 103) u107 107)⟩,⟨(R u113 Z2604 113),Z7148,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3722,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5191 u60 60) u124 124),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1960,Z6540,Z1960,Z1960⟩,⟨Z2822,(R Z7297 u80 80),Z2822,Z2822⟩⟩,⟨⟨Z507,(R (R Z4741 u8 8) u72 72),Z507,Z507⟩,⟨Z1411,Z5541,Z1411,Z1411⟩,⟨Z2172,(R Z6764 u80 80),Z2172,Z2172⟩,⟨(R Z2995 u124 124),(R Z7443 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z715,(R (R Z4837 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1531 93),Z5976,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z6907,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3284,Z7607,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7817,Z88⟩,⟨Z1101,Z5027,Z1101,Z1101⟩,⟨Z1845,(R Z6314 u80 80),Z1845,Z1845⟩,⟨(R u84 Z2667 84),Z7182,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u39 Z316 39),Z3767,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1315,(R (R Z5255 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u39 Z1983 39),Z6608,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2852,Z7319,Z2852,Z2852⟩⟩,⟨⟨Z544,(R (R Z4761 u8 8) u72 72),Z544,Z544⟩,⟨(R u84 Z1447 84),(R (R Z5651 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R u43 Z2214 43) u44 44) u47 47),(R Z6790 u80 80),(R (R (R u43 Z2214 43) u44 44) u47 47),(R (R (R u43 Z2214 43) u44 44) u47 47)⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7463 u80 80),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4857 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1568 29),Z6052,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2467 108),Z6951,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3315 u124 124),Z7706,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1133 88),Z5071,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1861 108),Z6360,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2749,Z7206,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5309,Z1349,Z1349⟩,⟨(R u39 Z2038 39),Z6676,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u88 Z2881 88),Z7364,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z576,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z576,Z576⟩,⟨(R u29 Z1483 29),Z5736,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6839,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3183,Z7492,Z3183,Z3183⟩⟩,⟨⟨Z883,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z883,Z883⟩,⟨(R Z1628 u24 24),Z6140,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7054,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3353,Z7736,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z7770,(R u65 Z20 65)⟩,⟨Z979,Z4935,Z979,Z979⟩,⟨Z1751,Z6220,Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z7092,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1181 88),Z5147,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z6448,Z1940,Z1940⟩,⟨Z2785,Z7266,Z2785,Z2785⟩⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨(R (R Z2133 u97 97) u107 107),Z6743,(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,⟨Z2965,(R Z7405 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4822 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6871,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z7541,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7803,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4991,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7162,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3737,Z283,Z283⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5215,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1966,Z6556,Z1966,Z1966⟩,⟨Z2835,(R Z7302 u80 80),Z2835,Z2835⟩⟩,⟨⟨Z511,(R (R Z4747 u8 8) u72 72),Z511,Z511⟩,⟨Z1416,(R (R Z5584 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u108 Z2176 108),Z6770,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2999,(R Z7448 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4842 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),Z5996,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z6917 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,Z7630,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7839,(R u1 Z92 1)⟩,⟨Z1114,Z5047,Z1114,Z1114⟩,⟨(R u108 Z1849 108),(R Z6326 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2681,Z7186,Z2681,Z2681⟩⟩,⟨⟨Z340,Z3795,Z340,Z340⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨(R u39 Z1990 39),Z6620,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2867,Z7344,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u107 107),(R (R Z4766 u8 8) u72 72),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u84 Z1456 84),(R (R Z5669 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2283 108),Z6804,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7467 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z778,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z778,Z778⟩,⟨(R u93 Z1582 93),Z6068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2478 108),Z6987,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3319,Z7710,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1871,Z6372,Z1871,Z1871⟩,⟨Z2762,Z7238,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z5428 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2047,Z6682,Z2047,Z2047⟩,⟨(R u88 Z2885 88),Z7372,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4800 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6845,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z7512,Z3206,Z3206⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4900 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1632 u24 24),Z6155,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u49 Z2525 49),(R Z7068 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,Z7742,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7774,(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z4957,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1759 u97 97),Z6228,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2577 49),Z7132,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5163,Z1190,Z1190⟩,⟨Z1947,Z6512,Z1947,Z1947⟩,⟨Z2791,Z7271,Z2791,Z2791⟩⟩,⟨⟨Z499,Z3889,Z499,Z499⟩,⟨Z1401,Z5517,Z1401,Z1401⟩,⟨Z2156,Z6753,Z2156,Z2156⟩,⟨Z2978,(R Z7421 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z682,(R (R Z4826 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1507 29),Z5956,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6876,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3267,Z7545,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7808,(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5000,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6288,Z1824,Z1824⟩,⟨Z2626,Z7168,Z2626,Z2626⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨(R u93 Z1286 93),Z5231,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6580,Z1971,Z1971⟩,⟨(R Z2839 u103 103),(R Z7306 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4751 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5596,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2182,Z6778,Z2182,Z2182⟩,⟨(R u43 Z3019 43),(R Z7452 u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z746 u47 47),(R (R Z4847 u8 8) u72 72),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R Z6937 u80 80),Z2435,Z2435⟩,⟨Z3304,Z7691,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3581,Z7848,(R u1 Z102 1)⟩,⟨Z1120,Z5053,Z1120,Z1120⟩,⟨(R u108 Z1853 108),(R Z6340 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2714 113),(R Z7193 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3813,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,(R (R Z5282 u60 60) u124 124),Z1329,Z1329⟩,⟨(R (R u39 Z2001 39) u47 47),Z6628,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2871,Z7352,Z2871,Z2871⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4771 u8 8) u72 72),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1470 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 (R Z2291 u107 107) 108) u124 124),Z6817,(R (R u108 (R Z2291 u107 107) 108) u124 124),(R (R u108 (R Z2291 u107 107) 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7478 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z784,(R (R Z4872 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1592 93),Z6084,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z7012,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,Z7724,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3632,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6396,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2771,Z7247,Z2771,Z2771⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨Z1359,(R (R Z5440 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2070,Z6688,Z2070,Z2070⟩,⟨(R u49 Z2895 49),Z7383,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4804 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1491 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6850,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨Z926,Z4904,Z926,Z926⟩,⟨(R Z1655 u80 80),Z6170,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7076 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z7746,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,Z7785,(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),Z4965,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1763 u97 97),Z6232,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2590 49),Z7141,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u88 Z1231 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1953,Z6524,Z1953,Z1953⟩,⟨(R u39 Z2803 39),Z7285,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z503,(R (R Z4737 u8 8) u72 72),Z503,Z503⟩,⟨Z1407,Z5528,Z1407,Z1407⟩,⟨(R u108 Z2164 108),Z6758,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2991,(R Z7436 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z694,(R (R Z4831 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1527 93),Z5966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6882,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3274,Z7589,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,Z7812,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5010,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R Z6300 u80 80),Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z7177,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z297 u72 72),Z3762,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1304 u81 81),Z5243,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,⟨Z2845,Z7311,Z2845,Z2845⟩⟩,⟨⟨Z533,(R (R Z4756 u8 8) u72 72),Z533,Z533⟩,⟨(R u84 Z1441 84),(R (R Z5614 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u43 Z2209 43),(R Z6785 u80 80),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R Z3046 u107 107) u124 124),(R Z7458 u80 80),(R (R Z3046 u107 107) u124 124),(R (R Z3046 u107 107) u124 124)⟩⟩,⟨⟨Z767,(R (R Z4852 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z6943 u80 80),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨(R Z3311 u124 124),Z7697,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z5062,Z1127,Z1127⟩,⟨Z1857,(R Z6344 u80 80),Z1857,Z1857⟩,⟨Z2731,(R Z7199 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z6664,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u88 Z2876 88),Z7357,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z568,(R (R Z4775 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1474 29),Z5723,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6833,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3179,(R Z7485 u80 80),Z3179,Z3179⟩⟩,⟨⟨Z793,(R (R Z4885 u8 8) u72 72),Z793,Z793⟩,⟨Z1604,Z6113,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z7039,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7731,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3641,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1169 u24 24),Z5129,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨Z2776,Z7253,Z2776,Z2776⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨Z1368,Z5453,Z1368,Z1368⟩,⟨(R (R Z2080 u72 72) u103 103),Z6700,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7391,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4811 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1495 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6855,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u47 47),Z7530,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z4917,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1730,Z6184,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R Z7081 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z7758,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,Z7765,(R u1 Z12 1)⟩,⟨(R u84 Z969 84),Z4928,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1737 u33 33),Z6214,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2554 113),Z7087,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3675,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1178 88),Z5144,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨Z2782,Z7260,Z2782,Z2782⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1386,(R (R Z5470 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2115 109),Z6712,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z7397,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4816 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R (R Z5866 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6861,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7537,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7794,(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),Z4979,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6260,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z7151,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3724,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5209,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1961,Z6548,Z1961,Z1961⟩,⟨Z2828,(R Z7298 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z508,(R (R Z4742 u8 8) u72 72),Z508,Z508⟩,⟨Z1412,(R (R Z5556 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u108 Z2173 108),Z6766,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2996 u124 124),(R Z7444 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4838 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z5980,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6909,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3286 u60 60),Z7611,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7833,(R u1 Z89 1)⟩,⟨Z1102,Z5028,Z1102,Z1102⟩,⟨(R u108 Z1846 108),(R Z6316 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2670 84),Z7183,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u39 Z319 39),Z3773,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u39 Z1984 39),Z6610,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2857,Z7323,Z2857,Z2857⟩⟩,⟨⟨Z546,(R (R Z4763 u8 8) u72 72),Z546,Z546⟩,⟨(R u84 Z1450 84),Z5653,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u43 Z2215 43) u47 47),(R Z6791 u80 80),(R (R u43 Z2215 43) u47 47),(R (R u43 Z2215 43) u47 47)⟩,⟨(R Z3051 u107 107),(R Z7464 u80 80),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4858 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1569 29),Z6060,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2469,Z6953,Z2469,Z2469⟩,⟨(R Z3316 u124 124),Z7707,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1134 88),Z5072,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1862 108),Z6369,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2750,Z7207,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5310 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2041,Z6678,Z2041,Z2041⟩,⟨(R u88 Z2882 88),Z7368,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z577,(R (R Z4782 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1484 93),Z5737,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7493,Z3195,Z3195⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4896 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1629,Z6148,Z1629,Z1629⟩,⟨Z2522,Z7057,Z2522,Z2522⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7771,(R u65 Z21 65)⟩,⟨Z980,Z4952,Z980,Z980⟩,⟨Z1752,Z6221,Z1752,Z1752⟩,⟨(R u113 Z2558 113),Z7093,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1182 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,Z6496,Z1943,Z1943⟩,⟨Z2786,Z7267,Z2786,Z2786⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨Z1393,Z5493,Z1393,Z1393⟩,⟨Z2136,Z6747,Z2136,Z2136⟩,⟨Z2966,(R Z7409 u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6872,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,Z7542,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7805,(R u65 Z62 65)⟩,⟨(R u84 Z1035 84),Z4992,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1819,Z6276,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3738,Z290,Z290⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨Z1967,Z6564,Z1967,Z1967⟩,⟨(R Z2836 u103 103),(R Z7303 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z512,Z512⟩,⟨Z1419,(R (R Z5585 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u108 Z2177 108),Z6773,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u43 Z3015 43),(R Z7449 u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z722,(R (R Z4844 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1536 93),Z6000,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z6931,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3298,Z7632,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7842,(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),(R (R Z5048 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,(R Z6328 u80 80),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z7187,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3797,Z343,Z343⟩,⟨Z1323,Z5267,Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z6624,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2868,Z7347,Z2868,Z2868⟩⟩,⟨⟨(R Z561 u107 107),(R (R Z4767 u8 8) u72 72),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R Z1462 u124 124),(R (R Z5690 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2286 108),Z6805,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7474 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z780,(R (R Z4866 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1583 93),Z6072,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2485 u80 80),Z7004,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3320,Z7711,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨Z1139,Z5100,Z1139,Z1139⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6380,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2763,Z7239,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),Z3855,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5429,Z1356,Z1356⟩,⟨(R Z2056 u8 8),Z6683,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u88 Z2886 88),Z7373,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z593,(R (R Z4801 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1488 93),Z5749,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,Z7513,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u88 Z1637 88),Z6156,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2526 49),(R Z7072 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z7743,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3463,Z7775,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4962,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1760 u97 97),Z6229,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2578 49),Z7136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z5174,Z1200,Z1200⟩,⟨Z1948,Z6514,Z1948,Z1948⟩,⟨(R u39 Z2795 39),Z7278,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z500,(R (R Z4733 u8 8) u72 72),Z500,Z500⟩,⟨Z1402,(R (R Z5518 u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2157 u44 44),Z6754,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2979,(R Z7422 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z688,(R (R Z4827 u8 8) u72 72),Z688,Z688⟩,⟨(R u29 Z1508 29),Z5960,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6877,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3268,Z7553,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7809,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5003,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z6290,Z1825,Z1825⟩,⟨Z2628,Z7169,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u72 72),Z3758,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6582,Z1972,Z1972⟩,⟨Z2840,Z7307,Z2840,Z2840⟩⟩,⟨⟨Z524,(R (R Z4753 u8 8) u72 72),Z524,Z524⟩,⟨(R (R Z1438 u20 20) u60 60),Z5597,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2187,(R Z6782 u80 80),Z2187,Z2187⟩,⟨(R Z3021 u60 60),(R Z7453 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4848 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1555 29),Z6016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2455,(R Z6938 u80 80),Z2455,Z2455⟩,⟨Z3305,Z7692,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,Z7850,(R u1 Z103 1)⟩,⟨(R u88 Z1122 88),(R (R Z5054 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1854,(R Z6341 u80 80),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R Z7194 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3823,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,Z5283,Z1330,Z1330⟩,⟨(R (R u39 Z2002 39) u47 47),Z6654,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2872,Z7353,Z2872,Z2872⟩⟩,⟨⟨Z565,(R (R Z4772 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1471 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 (R Z2292 u107 107) 108) u124 124),Z6829,(R (R u108 (R Z2292 u107 107) 108) u124 124),(R (R u108 (R Z2292 u107 107) 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7480 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z787,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z787,Z787⟩,⟨(R u93 Z1593 93),Z6098,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7015,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3328,Z7725,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3633,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1160,Z5123,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6400,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z7248,Z2772,Z2772⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨Z2073,Z6692,Z2073,Z2073⟩,⟨Z2916,Z7386,Z2916,Z2916⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4806 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1492 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6851,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3216,Z7522,Z3216,Z3216⟩⟩,⟨⟨(R Z934 u81 81),Z4907,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,Z6172,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z7078 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3403,Z7747,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3471,Z7786,(R u1 Z38 1)⟩,⟨(R u84 Z1025 84),Z4975,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1765,(R Z6234 u80 80),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z7142,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,Z3716,Z264,Z264⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5187 u60 60) u124 124),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1954,Z6528,Z1954,Z1954⟩,⟨(R u39 Z2807 39),Z7292,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z504,(R (R Z4738 u8 8) u72 72),Z504,Z504⟩,⟨Z1408,(R (R Z5529 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u108 Z2165 108),Z6759,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2992,(R Z7438 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z695,(R (R Z4834 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6883,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3278,Z7597,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z7813,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5017,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6308 u80 80),Z1834,Z1834⟩,⟨(R (R Z2652 u20 20) u60 60),Z7178,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3763,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,(R (R Z5244 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1976,Z6596,Z1976,Z1976⟩,⟨Z2846,Z7312,Z2846,Z2846⟩⟩,⟨⟨Z539,(R (R Z4757 u8 8) u72 72),Z539,Z539⟩,⟨Z1442,(R (R Z5647 u60 60) u124 124),Z1442,Z1442⟩,⟨(R (R (R u43 Z2210 43) u44 44) u47 47),(R Z6787 u80 80),(R (R (R u43 Z2210 43) u44 44) u47 47),(R (R (R u43 Z2210 43) u44 44) u47 47)⟩,⟨(R Z3047 u124 124),(R Z7459 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z768,(R (R Z4854 u8 8) u72 72),Z768,Z768⟩,⟨(R u29 Z1565 29),Z6028,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2459 u47 47),(R Z6944 u80 80),(R Z2459 u47 47),(R Z2459 u47 47)⟩,⟨(R Z3312 u124 124),Z7699,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5066,Z1128,Z1128⟩,⟨(R u108 Z1858 108),(R Z6346 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2734,(R Z7200 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z5304 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u39 Z2033 39),Z6668,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2877,Z7360,Z2877,Z2877⟩⟩,⟨⟨Z570,(R (R Z4777 u8 8) u72 72),Z570,Z570⟩,⟨(R u29 Z1475 29),Z5724,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z6834,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3180,(R Z7486 u80 80),Z3180,Z3180⟩⟩,⟨⟨Z796,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z796,Z796⟩,⟨Z1606,Z6115,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7047,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7732,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3652,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1170 u24 24),(R (R Z5135 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1925,Z6420,Z1925,Z1925⟩,⟨Z2777,Z7255,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨(R (R Z2081 u72 72) u103 103),Z6701,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z7393,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4812 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6857,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3237 u47 47),Z7531,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4918 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1733 u33 33),Z6192,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2550 113),Z7082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3422,Z7759,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3452,Z7767,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z970 84),Z4933,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1749,Z6216,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3680,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1179 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨Z2783,Z7263,Z2783,Z2783⟩⟩,⟨⟨Z489,Z3881,Z489,Z489⟩,⟨Z1389,(R (R Z5478 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2116 109),Z6729,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,(R Z7402 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4817 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6862,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,Z7538,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7795,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4981,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R Z1815 u97 97) u107 107),Z6264,(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,⟨(R u113 Z2612 113),Z7158,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨(R u88 Z1242 88),Z5211,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1962,Z6550,Z1962,Z1962⟩,⟨Z2831,(R Z7299 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z509,(R (R Z4744 u8 8) u72 72),Z509,Z509⟩,⟨Z1413,(R (R Z5569 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u108 Z2174 108),Z6768,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,(R Z7445 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4839 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),Z5988,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6912,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3292,Z7618,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z7835,(R u1 Z90 1)⟩,⟨Z1112,Z5038,Z1112,Z1112⟩,⟨Z1847,(R Z6318 u80 80),Z1847,Z1847⟩,⟨(R u84 Z2673 84),Z7184,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u39 Z320 39),Z3793,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1318,Z5264,Z1318,Z1318⟩,⟨(R u39 Z1987 39),Z6612,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2864 u24 24),Z7331,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z550,(R (R Z4764 u8 8) u72 72),Z550,Z550⟩,⟨Z1451,Z5656,Z1451,Z1451⟩,⟨(R u108 Z2279 108),(R Z6792 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3105,(R Z7465 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4859 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z6062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2472 108),Z6982,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1135 88),Z5090,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1864 108),Z6370,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,Z7209,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z5311 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2042,Z6680,Z2042,Z2042⟩,⟨Z2883,Z7369,Z2883,Z2883⟩⟩,⟨⟨Z579,(R (R Z4783 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1485 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,Z7495,Z3199,Z3199⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1630 u24 24),Z6150,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2523 49),Z7064,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z7739,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7772,(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z4954,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1755,Z6223,Z1755,Z1755⟩,⟨Z2575,Z7124,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),Z5158,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,Z6500,Z1945,Z1945⟩,⟨Z2787,Z7268,Z2787,Z2787⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨Z1394,(R (R Z5500 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2145,Z6748,Z2145,Z2145⟩,⟨(R Z2968 u60 60),(R Z7410 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4824 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5874,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6873,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3264,Z7543,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7806,(R u65 Z63 65)⟩,⟨(R u84 Z1039 84),Z4993,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1821,Z6280,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7166,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z6568,Z1968,Z1968⟩,⟨(R Z2837 u103 103),(R Z7304 u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z518,(R (R Z4749 u8 8) u72 72),Z518,Z518⟩,⟨Z1425,Z5594,Z1425,Z1425⟩,⟨(R u108 Z2178 108),Z6774,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u43 Z3016 43),(R Z7450 u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z724,(R (R Z4845 u8 8) u72 72),Z724,Z724⟩,⟨Z1552,Z6008,Z1552,Z1552⟩,⟨(R u109 Z2412 109),(R Z6932 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3299,Z7688,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,Z7844,(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R (R Z5051 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R Z6330 u80 80),Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R Z7191 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3799,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,(R (R Z5274 u60 60) u124 124),Z1327,Z1327⟩,⟨(R (R u39 Z1998 39) u47 47),Z6625,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2869,Z7348,Z2869,Z2869⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4769 u8 8) u72 72),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1468 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u124 124),Z6809,(R (R u108 (R Z2289 u107 107) 108) u124 124),(R (R u108 (R Z2289 u107 107) 108) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7476 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z781,(R (R Z4869 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z7008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z7721,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1140,Z5111,Z1140,Z1140⟩,⟨(R u45 Z1879 45),Z6382,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,Z7242,Z2768,Z2768⟩⟩,⟨⟨Z455,Z3857,Z455,Z455⟩,⟨Z1357,Z5432,Z1357,Z1357⟩,⟨Z2067,Z6684,Z2067,Z2067⟩,⟨Z2887,Z7375,Z2887,Z2887⟩⟩,⟨⟨Z594,(R (R Z4802 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6847,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z7514,Z3208,Z3208⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u88 Z1641 88),Z6164,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2527 49),(R Z7073 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7744,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3464,Z7782,Z35⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4963 u60 60) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1761 u97 97),Z6230,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2579 49),Z7137,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5175 u60 60) u124 124),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1950,Z6516,Z1950,Z1950⟩,⟨Z2796,Z7281,Z2796,Z2796⟩⟩,⟨⟨Z501,(R (R Z4734 u8 8) u72 72),Z501,Z501⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R Z2158 u44 44),Z6755,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2989,(R Z7434 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z692,(R (R Z4828 u8 8) u72 72),Z692,Z692⟩,⟨(R u29 Z1509 29),Z5962,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6880,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3272,Z7559,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,Z7810,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5008,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6292,Z1828,Z1828⟩,⟨(R Z2649 u60 60),Z7170,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3759,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z5234,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z6584,Z1973,Z1973⟩,⟨Z2841,Z7309,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4754 u8 8) u72 72),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5604,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u43 Z2203 43),(R Z6783 u80 80),(R u43 Z2203 43),(R u43 Z2203 43)⟩,⟨Z3038,(R Z7455 u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z748 u47 47),(R (R Z4849 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u44 44) u47 47),(R Z6940 u80 80),(R (R Z2456 u44 44) u47 47),(R (R Z2456 u44 44) u47 47)⟩,⟨Z3306,Z7695,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,Z7851,(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),(R (R Z5055 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1855 108),(R Z6342 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2720 113),(R Z7196 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3826,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,Z5294,Z1335,Z1335⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,⟨(R u88 Z2873 88),Z7354,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z566,(R (R Z4773 u8 8) u72 72),Z566,Z566⟩,⟨(R u29 Z1472 29),Z5721,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u124 124),Z6830,(R (R u108 (R Z2293 u107 107) 108) u124 124),(R (R u108 (R Z2293 u107 107) 108) u124 124)⟩,⟨Z3158,(R Z7481 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z789,(R (R Z4874 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1594 93),Z6100,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z7028,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,Z7727,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3635,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1165,(R (R Z5124 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z6408,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7249,Z2774,Z2774⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R (R Z2078 u72 72) u103 103),Z6694,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z7387,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4809 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1493 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u47 47),Z7523,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨Z1723,(R Z6174 u80 80),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z7079 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3410,Z7754,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3472,Z7789,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4976 u60 60) u124 124),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u43 (R u39 Z1770 39) 43),Z6244,(R u43 (R u39 Z1770 39) 43),(R u43 (R u39 Z1770 39) 43)⟩,⟨(R u113 Z2602 113),Z7144,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5188,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨Z2815,(R Z7293 u80 80),Z2815,Z2815⟩⟩,⟨⟨Z505,(R (R Z4739 u8 8) u72 72),Z505,Z505⟩,⟨Z1409,Z5538,Z1409,Z1409⟩,⟨(R u108 Z2166 108),Z6762,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2993 u124 124),(R Z7439 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z696,Z696⟩,⟨(R u93 Z1529 93),(R Z5970 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6887,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3279,Z7603,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7814,(R u65 Z71 65)⟩,⟨(R Z1091 u81 81),Z5025,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1837,(R Z6310 u80 80),Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u60 60),Z7179,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1309,Z5247,Z1309,Z1309⟩,⟨(R u39 Z1978 39),Z6598,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2848,Z7314,Z2848,Z2848⟩⟩,⟨⟨Z541,(R (R Z4758 u8 8) u72 72),Z541,Z541⟩,⟨(R u84 Z1444 84),Z5648,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R u43 Z2211 43) u44 44) u47 47),(R Z6788 u80 80),(R (R (R u43 Z2211 43) u44 44) u47 47),(R (R (R u43 Z2211 43) u44 44) u47 47)⟩,⟨(R (R Z3048 u107 107) u124 124),(R Z7460 u80 80),(R (R Z3048 u107 107) u124 124),(R (R Z3048 u107 107) u124 124)⟩⟩,⟨⟨Z769,(R (R Z4855 u8 8) u72 72),Z769,Z769⟩,⟨(R u29 Z1566 29),Z6036,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6945 u80 80),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨(R Z3313 u124 124),Z7703,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z5069,Z1131,Z1131⟩,⟨(R u108 Z1859 108),(R Z6348 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2744,(R Z7201 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z415 1),Z3837,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z5307 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u39 Z2035 39),Z6672,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u88 Z2879 88),Z7361,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z571,(R (R Z4779 u8 8) u72 72),Z571,Z571⟩,⟨(R u29 Z1476 29),Z5734,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2301 45),Z6837,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3181,(R Z7487 u80 80),Z3181,Z3181⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1625,Z6120,Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z7049,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,Z7733,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3653,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1172 u24 24),Z5136,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1928,Z6428,Z1928,Z1928⟩,⟨Z2778,Z7256,Z2778,Z2778⟩⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,⟨Z1370,Z5460,Z1370,Z1370⟩,⟨Z2083,Z6704,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7394,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4813 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1497 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,Z7533,Z3242,Z3242⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z4919,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),Z6200,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2551 113),Z7084,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3427,Z7760,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7768,(R u65 Z19 65)⟩,⟨(R u84 Z971 84),(R (R Z4934 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1750,Z6218,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z7091,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨(R u88 Z1180 88),Z5146,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1939,Z6444,Z1939,Z1939⟩,⟨Z2784,Z7264,Z2784,Z2784⟩⟩,⟨⟨Z491,Z3882,Z491,Z491⟩,⟨Z1390,(R (R Z5491 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z6730,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2956,(R Z7403 u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4819 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6869,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,Z7540,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7796,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4988 u60 60) u124 124),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R (R (R Z1817 u97 97) u103 103) u107 107),Z6272,(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,⟨(R u113 Z2613 113),Z7159,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5213,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1963,Z6552,Z1963,Z1963⟩,⟨(R Z2834 u103 103),(R Z7301 u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z510,(R (R Z4746 u8 8) u72 72),Z510,Z510⟩,⟨Z1414,(R (R Z5581 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u108 Z2175 108),Z6769,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2998 u124 124),(R Z7447 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4840 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z5992,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6916,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,Z7625,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7836,(R u1 Z91 1)⟩,⟨Z1113,(R (R Z5039 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1848,(R Z6320 u80 80),Z1848,Z1848⟩,⟨(R Z2675 u124 124),Z7185,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3794,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1321,(R (R Z5265 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u39 Z1989 39),Z6616,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2865 u24 24),Z7343,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z555,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z555,Z555⟩,⟨(R u84 Z1453 84),(R (R Z5660 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2281 108),Z6798,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7466 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R (R Z4864 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1581 93),Z6063,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2473 108),Z6984,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3318,Z7709,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1136 88),Z5095,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1867,Z6371,Z1867,Z1867⟩,⟨Z2757,Z7217,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5427,Z1354,Z1354⟩,⟨Z2044,Z6681,Z2044,Z2044⟩,⟨(R u88 Z2884 88),Z7371,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z582,(R (R Z4799 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1486 93),Z5746,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6843,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z7497,Z3205,Z3205⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4899 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1631 u24 24),Z6154,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),Z7067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7740,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7773,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4955,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1756,Z6224,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z7128,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z5162 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1946,Z6504,Z1946,Z1946⟩,⟨Z2789,Z7270,Z2789,Z2789⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨Z1396,(R (R Z5506 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2154,(R Z6749 u80 80),Z2154,Z2154⟩,⟨(R Z2970 u60 60),(R Z7415 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4825 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5935,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6874,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3266,Z7544,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7807,(R u65 Z64 65)⟩,⟨Z1042,(R (R Z4999 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7167,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨(R u93 Z1281 93),Z5220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6572,Z1969,Z1969⟩,⟨(R Z2838 u103 103),(R Z7305 u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4750 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1434 u20 20),(R (R Z5595 u60 60) u124 124),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2180,Z6777,Z2180,Z2180⟩,⟨(R u43 Z3018 43),(R Z7451 u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z729,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z729,Z729⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z6936 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3300,Z7689,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7846,(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z5052,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1852 108),(R Z6338 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2713 113),(R Z7192 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3800,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,Z5281,Z1328,Z1328⟩,⟨(R (R u39 Z1999 39) u47 47),Z6627,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u88 Z2870 88),Z7351,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z563 u107 107),(R (R Z4770 u8 8) u72 72),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u29 Z1469 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R Z2290 u107 107) 108),Z6810,(R u108 (R Z2290 u107 107) 108),(R u108 (R Z2290 u107 107) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7477 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z783,(R (R Z4871 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1591 93),Z6082,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z7011,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7722,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3620,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1146,(R (R Z5112 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u45 Z1880 45),Z6392,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2769,Z7243,Z2769,Z2769⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨Z2068,Z6686,Z2068,Z2068⟩,⟨Z2893,Z7376,Z2893,Z2893⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4803 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6848,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7516,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4903 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u88 Z1650 88),Z6168,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2528 49),(R Z7074 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3376,Z7745,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,Z7784,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4964,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1762 u97 97),Z6231,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),Z7139,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u88 Z1229 88),Z5176,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,Z6520,Z1951,Z1951⟩,⟨(R u39 Z2797 39),Z7282,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z502,(R (R Z4736 u8 8) u72 72),Z502,Z502⟩,⟨Z1406,Z5521,Z1406,Z1406⟩,⟨(R Z2159 u44 44),Z6756,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,(R Z7435 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z693,(R (R Z4829 u8 8) u72 72),Z693,Z693⟩,⟨(R u29 Z1510 29),Z5964,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z6881,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3273,Z7587,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7811,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z5009 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R Z6296 u80 80),Z1830,Z1830⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7173 u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3761,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5235,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z6588,Z1974,Z1974⟩,⟨Z2843,Z7310,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4755 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1440,(R (R Z5605 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u43 Z2205 43),(R Z6784 u80 80),(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨Z3043,(R Z7456 u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4850 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1557 29),Z6022,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6941 u80 80),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3310,Z7696,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),Z5061,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1856,(R Z6343 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z7197 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3827,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,(R (R Z5295 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u39 Z2031 39),Z6660,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u88 Z2875 88),Z7356,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z567,(R (R Z4774 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1473 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6831,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3169,(R Z7484 u80 80),Z3169,Z3169⟩⟩,⟨⟨Z790,(R (R Z4875 u8 8) u72 72),Z790,Z790⟩,⟨(R u93 Z1595 93),Z6104,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z7029,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,Z7730,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3639,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R (R Z1920 u97 97) u103 103),Z6412,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2775,Z7251,Z2775,Z2775⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1365,(R (R Z5451 u60 60) u124 124),Z1365,Z1365⟩,⟨(R (R Z2079 u72 72) u103 103),Z6696,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1494 93),Z5800,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u47 47),Z7525,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z4912,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1729,Z6180,Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R Z7080 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z7757,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3488,Z7790,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4977,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R (R Z1812 u97 97) u103 103) u107 107),Z6252,(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,⟨(R u113 Z2603 113),Z7147,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3719,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1236 88),(R (R Z5190 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1957,Z6536,Z1957,Z1957⟩,⟨Z2818,(R Z7296 u80 80),Z2818,Z2818⟩⟩,⟨⟨Z506,(R (R Z4740 u8 8) u72 72),Z506,Z506⟩,⟨Z1410,(R (R Z5539 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2171,Z6763,Z2171,Z2171⟩,⟨(R Z2994 u124 124),(R Z7442 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,(R (R Z4836 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1530 93),(R Z5972 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6901,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3280,Z7604,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z87,Z3538,Z7816,Z87⟩,⟨Z1095,(R (R Z5026 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1842 u44 44),(R Z6312 u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7180,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z314,Z3765,Z314,Z314⟩,⟨Z1311,Z5254,Z1311,Z1311⟩,⟨(R u39 Z1980 39),Z6600,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2851,Z7318,Z2851,Z2851⟩⟩,⟨⟨Z543,(R (R Z4759 u8 8) u72 72),Z543,Z543⟩,⟨Z1445,Z5649,Z1445,Z1445⟩,⟨(R (R (R u43 Z2212 43) u44 44) u47 47),(R Z6789 u80 80),(R (R (R u43 Z2212 43) u44 44) u47 47),(R (R (R u43 Z2212 43) u44 44) u47 47)⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7462 u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z6046,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2466 108),Z6950,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3314,Z7704,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1132 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,Z6352,Z1860,Z1860⟩,⟨Z2748,Z7205,Z2748,Z2748⟩⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,⟨Z1347,Z5308,Z1347,Z1347⟩,⟨(R u39 Z2036 39),Z6674,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2880,Z7362,Z2880,Z2880⟩⟩,⟨⟨Z573,(R (R Z4780 u8 8) u72 72),Z573,Z573⟩,⟨(R u29 Z1477 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6838,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3182,(R Z7488 u80 80),Z3182,Z3182⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4888 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1627 u24 24),Z6128,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2515 113),Z7052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7735,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3671,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1175 88),Z5137,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1930,Z6430,Z1930,Z1930⟩,⟨Z2780,Z7257,Z2780,Z2780⟩⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,⟨Z1380,(R (R Z5461 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6708,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨(R u113 Z2939 113),Z7395,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4814 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3245,Z7535,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z967 84),Z4922,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1735 u33 33),Z6204,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,Z7761,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37154 ok37154)
