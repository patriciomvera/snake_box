import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s39340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 108862053744710) (lf 57349)) (node (lf 59926403915789) (lf 963875879145439267) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 9298077833243826683932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 954868679756595264) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3309935) (lf 140754334613612) (lf 2885804043)) (node (lf 65424633258007) (lf 14362894422) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 963857187447881758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 139653010145376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465171) (lf 138549405024380) (lf 7674593222366639472676) (lf 29139004465171)) (node (lf 8389107741) (lf 1116985076229275688) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 95669054717996) (lf 8389369885) (lf 8389369885)) (node (lf 1153058410315284712) (lf 1130533258238197772) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414891845003001860) (lf 900814488306475052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 138548129792078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 7896161322331974303790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 135250333057046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3359055) (lf 138002668650576) (lf 1138823)) (node (lf 7449468967) (lf 918844288233209928) (lf 7449468967) (lf 7449468967)) (node (lf 44535523139655) (lf 6346436652957855711262) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 136352327729216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 3391869) (lf 5905743880) (lf 95118293049483)) (node (lf 1499305) (lf 16644595832) (lf 1499305) (lf 1499305)) (node (lf 103367511432038939215151174) (lf 139648580960286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511271) (lf 10402054152) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10256777031044682629126) (lf 1008895937198424092) (lf 882796792335859750) (lf 10256777031044682629126)) (node (lf 4228309039) (lf 900815592649981998) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 9371810775139363586092) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 891797947900542990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 864786790262095907) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1144052853481914492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 7896071253637961613364) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 1071946881670430756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 138004547862616) (lf 4630618117)) (node (lf 4362444841) (lf 954875284275494988) (lf 4362444841) (lf 4362444841)) (node (lf 53331750412361) (lf 7379481342685233922078) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 9372062992111659581512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 89620802043934) (lf 1044949469739221000) (lf 7527046286980775231620)) (node (lf 1007677) (lf 864776900026302492) (lf 1007677) (lf 1007677)) (node (lf 66526963769429) (lf 7895990182247599030312) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204444672183) (lf 127553751547912) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 1071964470836396100) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 900819990696493110) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 1116987273641574444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 137999849668628) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 22542605918217) (lf 864790095440904244) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 6715389547731715719196) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 7896071254737473241142) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1130531060959739942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 1130537662458789992) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 138546787237955) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 8264961087021922041886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9150548947436481200212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 13087408206) (lf 882783598196326414) (lf 6420178585566483398790)) (node (lf 1466539) (lf 918821195066474526) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 918826688195428392) (lf 1826971) (lf 1826971)) (node (lf 66528440393817) (lf 137998104690700) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1581201) (lf 878297596123529256) (lf 1062963868517204048) (lf 1581201)) (node (lf 97926681115943860034904130) (lf 109960827093064) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942147) (lf 100067235512366) (lf 942147) (lf 942147)) (node (lf 1157563659344150720) (lf 135250333057044) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7181017131) (lf 954863187500105782) (lf 7181017131) (lf 7181017131)) (node (lf 127557309112518) (lf 9297978754052024352796) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282196222757368004648) (lf 138550679928886) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309873) (lf 138001863344196) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3260741) (lf 1062958374113345606) (lf 548869)) (node (lf 130304812884133) (lf 12885426211) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 9150539909450900865052) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1144019866924728384) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3342709) (lf 1130538762373087342) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 1135024762163740739) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134154714497220) (lf 7896161313535881281566) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905641074869) (lf 16844546056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 7674737337554715590692) (lf 46732801187861)) (node (lf 12685058221) (lf 864785696119324716) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 98967589650476) (lf 14832804045) (lf 14832804045)) (node (lf 1007731) (lf 1130537656284774412) (lf 1007731) (lf 1007731))) (node (node (lf 125905692598437) (lf 107213927071788) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 1117009265485086804) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 117659421818926) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1130494776941264932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1130533262801600592) (lf 1204363)) (node (lf 61026049777679) (lf 963880282359513160) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 92369580261406) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 9372062987713613070400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112709673787525) (lf 3539325) (lf 891820483057057800) (lf 112709673787525)) (node (lf 1581237) (lf 17046986878) (lf 1581237) (lf 1581237)) (node (lf 135804653068487) (lf 6715389554328785485864) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 91269867290632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 13087506460) (lf 9003056034351061729318) (lf 253979)) (node (lf 8523341871) (lf 1116988374764159022) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 109962706092076) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902529086) (lf 85221681332238) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 96218610196615) (lf 918841538044854318) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 7084261378811794538524) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 9371810779537410097204) (lf 16443547813) (lf 16443547813)) (node (lf 3326231) (lf 140748495478820) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 134148673929304) (lf 11074117765)) (node (lf 167130062766120) (lf 1008918479804039244) (lf 167130062766120) (lf 167130062766120)) (node (lf 123709085556937) (lf 6715425577628246376478) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017663150) (lf 117661435084876) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 43432789794827) (lf 95668451541038) (lf 134148203937800) (lf 43432789794827)) (node (lf 417835) (lf 954848892573876252) (lf 417835) (lf 417835)) (node (lf 761939) (lf 100066832859176) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 130852286480392) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12819095695) (lf 954870333990141982) (lf 9076861041537218084932) (lf 12819095695)) (node (lf 2105537) (lf 12214992950) (lf 2105537) (lf 2105537)) (node (lf 17248821471) (lf 117659287601196) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002305) (lf 138001997414420) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241161) (lf 107214463942708) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 774704903049543708) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 9371810780636921724982) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 1130534359494672422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 140753058619496) (lf 13355835527)) (node (lf 33538661720085) (lf 1008922877850550356) (lf 33538661720085) (lf 33538661720085)) (node (lf 16309215443) (lf 9371765731446508404766) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 136353669906516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 783713206245908614) (lf 117658684096598) (lf 936838887815544852) (lf 783713206245908614)) (node (lf 2056363) (lf 1116979578671136798) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 11274928168) (lf 2056395) (lf 2056395)) (node (lf 1693419988264484952) (lf 747682759690207244) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 303139) (lf 107213658636328) (lf 140751447720016) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1135017066924834888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 105564793733166) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 107762541953046) (lf 3219847) (lf 3219847))) (node (node (lf 15772000427) (lf 12215148598) (lf 15772000427) (lf 15772000427)) (node (lf 5302214667) (lf 7822284264148849655836) (lf 5302214667) (lf 5302214667)) (node (lf 13282196222757233557544) (lf 7896107289032050409536) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359031) (lf 1130533261996294212) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1098987171132375110) (lf 155659)) (node (lf 1062952877763674276) (lf 1116998271643877440) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 9150548916650155622428) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 9298113881832055013440) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 3277175) (lf 1130538762775740532) (lf 42333143932939)) (node (lf 135801968418983) (lf 15033172003) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 9371900839435329765406) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 129752774959212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645553156100) (lf 864780749122306076) (lf 8781587017975575740452) (lf 10182981059645553156100)) (node (lf 16980091053) (lf 954857688666898476) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 100067101294636) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 85221680775182) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 963877534184423468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 1117010364996714582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 138550143057966) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 1130512369127571492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 1107999867945271376) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 1117002669690388552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52232104501263) (lf 7379472335485979164702) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413527748780) (lf 7896161336625625464904) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 3441023) (lf 1107993268392067080) (lf 95118293049477)) (node (lf 2039989) (lf 1144050653250650179) (lf 2039989) (lf 2039989)) (node (lf 135254360342726) (lf 774711500119310376) (lf 135254360342726) (lf 135254360342726)) (node (lf 113039213253971786519593046) (lf 108862053597192) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1269899) (lf 1135014318951071772) (lf 7674737355146901635140) (lf 1269899)) (node (lf 17114341567) (lf 918833289694380084) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 7822338316140471222316) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 1071941932995690510) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005875364007) (lf 11677319203) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 86871887822876) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 9150503893848021368884) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 1130511269750145062) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3408225) (lf 17181139032) (lf 1105927)) (node (lf 7717953587) (lf 1135019267223158860) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734856) (lf 7896017198347805163550) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 139651667968076) (lf 7852679251) (lf 7852679251))) (node (node (lf 9961448981879698046982) (lf 100066498052150) (lf 9002749775282748817420) (lf 9961448981879698046982)) (node (lf 1548467) (lf 1144000076923781148) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 9298023796645367906344) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 135250333057032) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1581215) (lf 10940039198) (lf 936857580050448454) (lf 1581215)) (node (lf 614467) (lf 900825488254632000) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 138550008840236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751841) (lf 16845045780) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 7046766601) (lf 1008913530995081268) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614661) (lf 9150359765465805717532) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1008906378532208694) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 1130538757541249062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989884648439812) (lf 3457387) (lf 1099008061853302892) (lf 1188989884648439812)) (node (lf 11363716799950764785684) (lf 1117009263874179139) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 46734814781461) (lf 105563719991326) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389300) (lf 9372062998708729348180) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14026940559) (lf 123158389719136) (lf 1108015258624950292) (lf 14026940559)) (node (lf 4362575917) (lf 783718703803252776) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9150548923247225389096) (lf 6510321741) (lf 6510321741)) (node (lf 16712130805) (lf 1130512367516958732) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351843) (lf 11274838056) (lf 1108015258624950360) (lf 1351843)) (node (lf 125908377215173) (lf 13691387980) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 109962840309806) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 114359611818006) (lf 3326211) (lf 3326211))) (node (node (lf 1417261) (lf 1144014369366499382) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9298023790048298139676) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 9371846814931498893376) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506491) (lf 1130537660042870852) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 140750777180230) (lf 1138821)) (node (lf 1062952877763625100) (lf 1144019869408149568) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 138548935098396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 9298122889031309770816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 140753998405750) (lf 9887652997285959254020)) (node (lf 12282405033) (lf 1117015863829921888) (lf 12282405033) (lf 12282405033)) (node (lf 47834326425623) (lf 123155906297886) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150688575524852891828) (lf 85221680726024) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30238650327047) (lf 954852741669879836) (lf 140748494929956) (lf 30238650327047)) (node (lf 4362592311) (lf 1144008873016803372) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 7822284272944942678060) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 747682759824424974) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 1116987276527599660) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 16912613500) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 7084369478396991160372) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 1044925283906158628) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 140754334384208) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1135017070347386952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 94568603549726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 9371909869724328706120) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6346382602072256233604) (lf 107214463729699) (lf 1044943972181000200) (lf 6346382602072256233604)) (node (lf 2039977) (lf 774704907478728732) (lf 2039977) (lf 2039977)) (node (lf 66526426882133) (lf 9371720700947792756776) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538391) (lf 5905801224) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 990895282651873420) (lf 810737553727979550) (lf 936856480538820676) (lf 990895282651873420)) (node (lf 12819226783) (lf 1116991673299042356) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 9150503889449974857772) (lf 1843297) (lf 1843297)) (node (lf 140204310388959) (lf 140747891392526) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8486322021408760414342) (lf 1116988376039227438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 7527028272577902870556) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 9371954894725486215220) (lf 7986864231) (lf 7986864231)) (node (lf 3440927) (lf 1130517866820010022) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1130533264412213352) (lf 4764803079)) (node (lf 16308936883) (lf 117660831105102) (lf 16308936883) (lf 16308936883)) (node (lf 123159329702032) (lf 9371756724247253647390) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662515) (lf 14362001486) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387271) (lf 109964250185800) (lf 9076861010750892507148) (lf 96216999387271)) (node (lf 1564851) (lf 810734804009386014) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 7896107275837910876200) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 17181925384) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1581213) (lf 1116999920575774750) (lf 140750776631366) (lf 1581213)) (node (lf 1663171) (lf 12886081600) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 7379517380278345973806) (lf 827459) (lf 827459)) (node (lf 1157564759124410560) (lf 138004547862548) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15637749925) (lf 1144013269854871604) (lf 15637749925) (lf 15637749925)) (node (lf 1044949476249747652) (lf 98966515908636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 9298113876334496874550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 1130512371275055172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989886728839172) (lf 3342701) (lf 1108015258960576620) (lf 1188989886728839172)) (node (lf 12685058213) (lf 1144030862041055299) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610133) (lf 109961766567966) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320629) (lf 138552827412566) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675923) (lf 1597584) (lf 140751447654422) (lf 1543675923)) (node (lf 4094074909) (lf 92368641048616) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 139649252048936) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283625) (lf 137998105247756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 810742501865848876) (lf 9076870070726705397868) (lf 1351717)) (node (lf 117111747289221) (lf 116557896908878) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 954858784151945262) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 138004279394326) (lf 3482023) (lf 3482023))) (node (node (lf 59926403964941) (lf 105558351306816) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 109961632350236) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 112163071557696) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408193) (lf 140750642700356) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 138001997561926) (lf 90117)) (node (lf 95119232770189) (lf 963875884313002048) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 10469621788) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 963875879145553984) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 3342703) (lf 1099009161364930670) (lf 9597722763)) (node (lf 65424633159703) (lf 1117010363385823299) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 10603839518) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 138555109113976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190509587) (lf 139647641436227) (lf 9002758795676143108132) (lf 46731190509587)) (node (lf 12953559221) (lf 1134999474738790440) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 7084360466799689891884) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 1071941932861472780) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 918828892922937388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 139647641436238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8265096203806836424750) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 17181138966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3457359) (lf 1044949473161969744) (lf 1204359)) (node (lf 7449468943) (lf 109964249645128) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 6420223629252828135454) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307497500845) (lf 138551351017536) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479093899) (lf 3416479) (lf 936838887815544840) (lf 112710479093899)) (node (lf 16711606441) (lf 16912769148) (lf 16711606441) (lf 16711606441)) (node (lf 103366625961301253300994070) (lf 9298275992726942973982) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827109511255) (lf 16844505096) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 1008913529384468508) (lf 8560181054193896308774) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 95667175931950) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 7527172396562072010796) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1130512367651176462) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120682653817520134) (lf 900815587817930787) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 6198817663272125448220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 105565196386356) (lf 15906676933) (lf 15906676933)) (node (lf 3162391) (lf 1098968479434702884) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 130852286480472) (lf 2483200005)) (node (lf 1369129474180087848) (lf 963882481382768716) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53331750395977) (lf 8264925058224903012382) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663206) (lf 13690847308) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7527046286980976582788) (lf 86871082819614) (lf 140751447654408) (lf 7527046286980976582788)) (node (lf 516147) (lf 900805697045331996) (lf 516147) (lf 516147)) (node (lf 66526963769417) (lf 95668786282536) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775440087) (lf 138004279394312) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399830) (lf 900827138461597726) (lf 1107993268392230980) (lf 10551960982613777399830)) (node (lf 1581247) (lf 918834389206007862) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315920) (lf 7896161321232462676012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 107762541953044) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241189) (lf 864790088998453300) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 7084324429206577840156) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 105565330604086) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1062940781927301158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 1108013062084804712) (lf 4764917767)) (node (lf 1482805) (lf 139651063988302) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 100066161770526) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 9371909876321398472788) (lf 2007157) (lf 2007157))) (node (node (lf 711647915559436422) (lf 116559172468820) (lf 1153029266276384782) (lf 711647915559436422)) (node (lf 1466523) (lf 86871082909726) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 7822338313941447966760) (lf 1728715) (lf 1728715)) (node (lf 66528440295513) (lf 85221546573836) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1843345) (lf 810740295393411107) (lf 1071971067906162768) (lf 1843345)) (node (lf 97926090784102505085681668) (lf 954873081829687368) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 7379562416274619760686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 17181925396) (lf 3162371) (lf 3162371))) (node (node (lf 90068884478223274941366282) (lf 954863182198366262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127557309112516) (lf 9371765730346996776988) (lf 127557309112516) (lf 127557309112516)) (node (lf 13282128667113555558440) (lf 9372080996614564446262) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326257) (lf 1044942876092203076) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 1130533262130511942) (lf 90119)) (node (lf 130303739076749) (lf 12886237248) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 9298113862040845713436) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 7896161332227578953792) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 140753461534830) (lf 7453250302387237781643)) (node (lf 16577388723) (lf 1135024766928781398) (lf 16577388723) (lf 16577388723)) (node (lf 1098999269653364932) (lf 116558836432926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 10402881544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046450943836164) (lf 810737553593761820) (lf 936838888352776228) (lf 10182981046450943836164)) (node (lf 12685058205) (lf 900814493138354220) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 9297969755648862617644) (lf 16980353237) (lf 16980353237)) (node (lf 1007723) (lf 1107970729880502284) (lf 1007723) (lf 1007723))) (node (node (lf 99517145063557) (lf 954857689941966892) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630151012359) (lf 1135023663994601556) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047258149) (lf 9150548926545760272430) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 882795697320525860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1071971070926241872) (lf 1335435)) (node (lf 131403384971407) (lf 963880284506996808) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 9371702681051725103134) (lf 43435743043599) (lf 43435743043599)) (node (lf 1067481769849749676) (lf 9372081002112122585152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293082253) (lf 3359103) (lf 936856480001851400) (lf 95118293082253)) (node (lf 16711688373) (lf 17046683715) (lf 16711688373) (lf 16711688373)) (node (lf 1108007568553951430) (lf 7084324435803647606824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260727) (lf 137999849668616) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 1116982328255512604) (lf 1153049059096592422) (lf 1286299)) (node (lf 8523341855) (lf 819754097892048948) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9150485875051465343020) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 1044920335231418382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 107214061289518) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 7822131141761518780444) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7527172400960118521908) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 140748495216676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 138005084799064) (lf 13221601413)) (node (lf 167130062749736) (lf 13691543628) (lf 167130062749736) (lf 167130062749736)) (node (lf 114912724066449) (lf 7527082316872943042590) (lf 114912724066449) (lf 114912724066449)) (node (lf 139654017630382) (lf 123158993305676) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 25840603750407) (lf 98966986424372) (lf 17180590088) (lf 25840603750407)) (node (lf 1007667) (lf 10470162460) (lf 1007667) (lf 1007667)) (node (lf 778323) (lf 7822284270745919422504) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 138004682096648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 999903581552459918) (lf 963859941058854942) (lf 1153051260133146692) (lf 999903581552459918)) (node (lf 1597507) (lf 1116992772810670134) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 9150548925446248644652) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969569) (lf 114359611818004) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2751766537) (lf 954862087988478004) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 7822194192156302082076) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 7896107283534492270646) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 1098969578946330662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 140754334580840) (lf 13356032135)) (node (lf 64324987297813) (lf 14227767331) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 7379562407478526738462) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 138552693194836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206178758790) (lf 117657408553027) (lf 114355115524116) (lf 783713206178758790)) (node (lf 2056347) (lf 1134993977180651550) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 116559507521576) (lf 1663131) (lf 1663131)) (node (lf 1693419988130267224) (lf 1130494775330652172) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 319523) (lf 954870334661230632) (lf 1153049061915164752) (lf 319523)) (node (lf 117111747322053) (lf 1144024266179592264) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 9298023799943902789678) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 138001863180310) (lf 3227907) (lf 3227907))) (node (node (lf 11745452171) (lf 13087719478) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7896071240443822080028) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 109964048269376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 1071964473856475204) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 1130537660177088582) (lf 548883)) (node (lf 1062944631225090188) (lf 1116998268757762112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 123155772080156) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 9371900858127027437632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 3342711) (lf 140753864188020) (lf 24740957888517)) (node (lf 135802505322663) (lf 15033720928) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 117658348077086) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513108) (lf 130852286586990) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30238650327059) (lf 900827138327379996) (lf 9002947946860493013028) (lf 30238650327059)) (node (lf 16980091037) (lf 11543904300) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 7379562415175108132908) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 85221680791566) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 11543085091) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 15033565280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 139649654702126) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 936838892849070116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3539285) (lf 1130538760359821392) (lf 1089541)) (node (lf 1071952929991475342) (lf 1117002666804314179) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 7527046288075924013086) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 116561655005256) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 3506559) (lf 140750642249736) (lf 112710479093893)) (node (lf 1581225) (lf 1144050657881211000) (lf 1581225) (lf 1581225)) (node (lf 135254830145734) (lf 7895981175048344272936) (lf 135254830145734) (lf 135254830145734)) (node (lf 113039213253971786519593014) (lf 138001997414408) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 891820484265033796) (lf 1286173)) (node (lf 12819292335) (lf 98965710815284) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 7896125292435443646508) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953151) (lf 1130534357884059662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005338427527) (lf 11678277678) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 9371657643955939688476) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 12080234548) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 891803996086911014) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 17180876888) (lf 1006706695)) (node (lf 7717969971) (lf 1135019264605519939) (lf 7717969971) (lf 7717969971)) (node (lf 1008921229187940496) (lf 98966650126366) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986896979) (lf 963886874261880910) (lf 7986896979) (lf 7986896979))) (node (node (lf 9961593105863866925062) (lf 107214598701110) (lf 1153029266142167052) (lf 9961593105863866925062)) (node (lf 1548459) (lf 756691608480841758) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7527172394363048755240) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 138005219033096) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1843359) (lf 10603749406) (lf 8560226107782356140102) (lf 1843359)) (node (lf 680003) (lf 918839886764146752) (lf 680003) (lf 680003)) (node (lf 843877) (lf 139649520484396) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 127553751547924) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11342766245) (lf 12080930868) (lf 11342766245) (lf 11342766245)) (node (lf 128106595147973) (lf 9297933718055750565916) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 12214452278) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 140748629696550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3195245) (lf 1130537662727225452) (lf 9740205152082650513412)) (node (lf 12148170917) (lf 1117009268907638868) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158293) (lf 9150449838557864919070) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 9372081013107238862932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14026940557) (lf 1179683) (lf 936838887815544854) (lf 14026940557)) (node (lf 4362575901) (lf 819747500822282280) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 123156577386536) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300009) (lf 936833944040112140) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1368227) (lf 13087604776) (lf 140753863868504) (lf 1368227)) (node (lf 117111478853765) (lf 1117004867438575692) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 9150485876150976970798) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 138002668584982) (lf 3350935) (lf 3350935))) (node (node (lf 3020251173) (lf 1144021519950659638) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710733) (lf 9371810766343270563868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 918839882334961728) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 1107993270875504708) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 140750776918086) (lf 1204357)) (node (lf 1433647) (lf 1144019866924638272) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 139648446742556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 9371909865326282195008) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 140753998143606) (lf 9887797121270128132100)) (node (lf 1499317) (lf 1135030262339436640) (lf 1499317) (lf 1499317)) (node (lf 65426781003799) (lf 9371954882630858309662) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 137998238859272) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830836371463) (lf 954870333855924252) (lf 1153049058962374692) (lf 47830836371463)) (node (lf 4362592303) (lf 810743600102408238) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 7896071249239915102252) (lf 6510338127) (lf 6510338127)) (node (lf 141304224719085) (lf 1130494775464869902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724216359) (lf 1116999921515298860) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 17046831230) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 100067638165556) (lf 16443580645) (lf 16443580645)) (node (lf 3326223) (lf 1130531060825522212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 127553751547992) (lf 4630585349)) (node (lf 3154485289) (lf 1144024267454660680) (lf 3154485289) (lf 3154485289)) (node (lf 1712209) (lf 9150359766565317345310) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 136352864600136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7526974222789667537028) (lf 116561319460899) (lf 1062958370958917640) (lf 7526974222789667537028)) (node (lf 1116998272919437480) (lf 783712106733486108) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 53332287348809) (lf 6641611585233067819048) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775538359) (lf 10402594824) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 878300893987373086) (lf 8560226106682844512324) (lf 1302559)) (node (lf 17114325167) (lf 1135006071808557108) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 9371864818334892130348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 90170355646484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 1116999921649516590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 92369446043676) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 138550545711156) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 91269867700262) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1071984265065775208) (lf 1543626759)) (node (lf 12282388627) (lf 1335374) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 7527091324072197799966) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880275) (lf 15033172046) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938927759) (lf 112161125957708) (lf 7674584203072756809742) (lf 96217938927759)) (node (lf 1564843) (lf 819742003264143390) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 109962437656616) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 698136016963354636) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843357) (lf 1144021518340046878) (lf 1153049061244076102) (lf 1843357)) (node (lf 1728707) (lf 1116998270368809024) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 819750794927980590) (lf 827427) (lf 827427)) (node (lf 9482770506747171569856) (lf 130852286480404) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 127554691580068) (lf 1144021519816441908) (lf 127554691580068) (lf 127554691580068)) (node (lf 114362699792580) (lf 7084369465202851627036) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908841) (lf 117659958689846) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 936856485035114564) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3162479) (lf 1130538762238869612) (lf 1138699)) (node (lf 16443154597) (lf 1144030866671910996) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 112160789856286) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 9372062999808240975958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 136350381768824) (lf 135247849783318) (lf 5570207763)) (node (lf 8389107765) (lf 954855489643642920) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 7379481350381815316524) (lf 6241820701) (lf 6241820701)) (node (lf 17249018101) (lf 1044920335097200652) (lf 17249018101) (lf 17249018101))) (node (node (lf 29140078370853) (lf 864785697394393132) (lf 9076897092324469669996) (lf 29140078370853)) (node (lf 125908377182341) (lf 117657408553038) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 963865983540903982) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 129752774836246) (lf 3514795) (lf 3514795))) (node (node (lf 3020201997) (lf 954868685058244672) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 7822338307344378200092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 9150503900445091135552) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440961) (lf 140754334285892) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 1044943975603830854) (lf 155653)) (node (lf 130303739125901) (lf 963875879145463872) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7896161312436369653788) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 12885540928) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3482023) (lf 1130537662861443182) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 1117010368419266646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120960574963908) (lf 1116979577060179998) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104933028021) (lf 139654620758136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004465157) (lf 734173611149213724) (lf 1153012775078117412) (lf 29139004465157)) (node (lf 12953559213) (lf 1144006673993547816) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 7527082324569524437036) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 1130534357749841932) (lf 1024123) (lf 1024123))) (node (node (lf 99517413531813) (lf 918841537910636588) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 963886878154211412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 116559910174766) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 17181925398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1130531063778312272) (lf 1335431)) (node (lf 61026049810471) (lf 954873077803057219) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 7084306415907579953182) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 139650862661696) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 3441021) (lf 140748494503944) (lf 112711552835723)) (node (lf 2039991) (lf 16912449603) (lf 2039991) (lf 2039991)) (node (lf 103367511432038939215151126) (lf 9372080983420424912926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511223) (lf 90170355646472) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 10940022812) (lf 936839987864404006) (lf 1269787)) (node (lf 8523341879) (lf 954858788178526254) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 7822320301741961707564) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 936833944174329870) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952352403462) (lf 900815593925050414) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 6346391615862070296604) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 9150449850652492824628) (lf 15906676901) (lf 15906676901)) (node (lf 3211543) (lf 1107975678689460260) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 138004682096728) (lf 4630683653)) (node (lf 167128854790184) (lf 963882483530252364) (lf 167128854790184) (lf 167128854790184)) (node (lf 1513254010252525640) (lf 95668115193886) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1144045712696983726) (lf 1117004865827618892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 92369916657704) (lf 127550328864776) (lf 1171471)) (node (lf 516123) (lf 918820095554846748) (lf 516123) (lf 516123)) (node (lf 12691900403601495457864) (lf 7527082322370501181480) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775308983) (lf 129752774836232) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613777399822) (lf 107212987547678) (lf 140750642413636) (lf 10551960982613777399822)) (node (lf 17248559295) (lf 100065222443062) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 116559775957036) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304359002361) (lf 138001863180308) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782921) (lf 878307492533633076) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 7379472334386467536924) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 9150449851752004452406) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 1130533259983028262) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1130538761970434152) (lf 4765048839)) (node (lf 29140480991253) (lf 963886881576763476) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 9150404802561591132190) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867123) (lf 123159530176596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 783705509597364358) (lf 116557896908867) (lf 9076861011850404134926) (lf 783705509597364358)) (node (lf 2056371) (lf 954849992085504030) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 112161460944936) (lf 2056403) (lf 2056403)) (node (lf 66528306077785) (lf 738675560435449868) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843393) (lf 819747494782369827) (lf 1098992666073038928) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 13422952520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 7822284274044454305838) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 90170355646486) (lf 3187075) (lf 3187075))) (node (node (lf 11745468587) (lf 963877534855512118) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7379562406379015110684) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 7527172407557188288576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 1130531062973005892) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1071965573368102982) (lf 155655)) (node (lf 130304812884109) (lf 12885450816) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9371900838335818137628) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 116561118134336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3211639) (lf 140754334629998) (lf 1155085)) (node (lf 16577454263) (lf 1144031961552699459) (lf 16577454263) (lf 16577454263)) (node (lf 134155184283844) (lf 9150539910550412492830) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104664461493) (lf 90170356359204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645553156114) (lf 819744752848519196) (lf 8560226089090658467876) (lf 10182981059645553156114)) (node (lf 16980091061) (lf 918828891647868972) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 7084369473998944649260) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 1130538755796418572) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 954857684640227372) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848834) (lf 1144030863249358932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 123156980039726) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 1130511269615927332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3293523) (lf 1130534362313244752) (lf 1597579)) (node (lf 131403384938639) (lf 13422362659) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 6420241643651337650206) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930401964) (lf 112163608428616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112710479126669) (lf 3383707) (lf 107758045659144) (lf 112710479126669)) (node (lf 1482921) (lf 17047249022) (lf 1482921) (lf 1482921)) (node (lf 122060220809414) (lf 7379472340983537303592) (lf 122060220809414) (lf 122060220809414)) (node (lf 69826975162423) (lf 107762541953032) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302683) (lf 1116999920441557020) (lf 9076861025044543668262) (lf 1302683)) (node (lf 12953575599) (lf 864790094165835828) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 9371846803936382615596) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 1130531059349127182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127004935774343) (lf 954858784151855150) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 7895918118056491204636) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 109963242962996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 140754334023716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 135250333057112) (lf 13221798021)) (node (lf 3691421747) (lf 13691805772) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 810734799580200990) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983726) (lf 136353133035596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794823) (lf 107214464483380) (lf 140753058463752) (lf 43432789794823)) (node (lf 94905178124558540946620442) (lf 1116978479159509020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 105564391079976) (lf 778267) (lf 778267)) (node (lf 140204310323383) (lf 134150821412872) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302685) (lf 963877533244899358) (lf 1153052359644790852) (lf 1302685)) (node (lf 565315) (lf 1135007171320184886) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 123156845821996) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969537) (lf 138002668584980) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 7046766629) (lf 963877534721294388) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 7895981168451274506268) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 109963377180726) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 1130537658029604902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 108862792384647) (lf 3309929) (lf 1071986464089030764) (lf 108862792384647)) (node (lf 11363464594523139899412) (lf 14227767363) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1744981) (lf 864777995108745246) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 139652204838996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956877) (lf 117660831580246) (lf 140751447654420) (lf 9731956877)) (node (lf 9224227824150015983770) (lf 1144001176435408926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 9150539916047970631720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300021) (lf 882790748511567884) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 352291) (lf 11274616867) (lf 9076861048134287851600) (lf 352291)) (node (lf 125907840344261) (lf 112159850348620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9371810776238875213870) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 108862053597206) (lf 3260675) (lf 3260675))) (node (node (lf 15772016811) (lf 1116992774085738550) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 105563585773596) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 9150485886046581620800) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 1130534361507938372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1107994370387132486) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1135012667535679552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 9371954881531346681884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 117660629778496) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 42333143932933) (lf 3424633) (lf 140753863925876) (lf 42333143932933)) (node (lf 1107989974220161190) (lf 15033172035) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 9150548917749667250206) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 85221546491912) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47830836371475) (lf 918841536836894748) (lf 9076734923155465437220) (lf 47830836371475)) (node (lf 9298023808193998979228) (lf 1116987275252531244) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976408625308) (lf 7527136367765052981292) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 738675560569667598) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 11544059948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1117015862554853472) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 9298276001523035996206) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 1130517866685792292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3359063) (lf 140751448268880) (lf 872488965)) (node (lf 1071961176664260750) (lf 1117002671837872200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 774706002561171486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 117661166649416) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 3539327) (lf 936857579513495560) (lf 112711552835717)) (node (lf 16711688361) (lf 711654512695427100) (lf 16711688361) (lf 16711688361)) (node (lf 1108007568553951430) (lf 94569274638376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 114359611817992) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020038606868) (lf 774708756708950046) (lf 8560181070686570725444) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 954862086713409588) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 8265060173910305767468) (lf 17114587295) (lf 17114587295)) (node (lf 141304358887647) (lf 1098963530759962638) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486322024707362447522) (lf 11677491246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 6346436651858344083484) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 116560312827956) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 1130512369261789222) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 17181925464) (lf 1543577607)) (node (lf 12282405043) (lf 1144026468625399884) (lf 12282405043) (lf 12282405043)) (node (lf 114912656949392) (lf 9150395795362336374814) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577896691) (lf 14227767374) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723245044522893318) (lf 105564056191040) (lf 936825694213242892) (lf 81605370723245044522893318)) (node (lf 1548443) (lf 774706006990356510) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 900812289685913640) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 17181138952) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12953313425) (lf 13087522846) (lf 1153035867104346182) (lf 12953313425)) (node (lf 1614019) (lf 105562780581952) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 9298276000423524368428) (lf 876645) (lf 876645)) (node (lf 141303956119745) (lf 138004279394324) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 128104447402149) (lf 1135006073083625524) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 7379481341585722294300) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 116560447045686) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 140754334040102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 1108015258624950299) (lf 9740205152082650513412)) (node (lf 16443154611) (lf 1135023665269669972) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610181) (lf 9298023791147809767454) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 123159664394326) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114358941237388) (lf 1335440) (lf 107758045659158) (lf 114358941237388)) (node (lf 8389140541) (lf 864783497096069160) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 136350717116456) (lf 6510321693) (lf 6510321693)) (node (lf 17249018103) (lf 1130517865075179532) (lf 17249018103) (lf 17249018103))) (node (node (lf 1400995) (lf 783720904101576748) (lf 140753998102616) (lf 1400995)) (node (lf 125907571875973) (lf 1135019265948090444) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 7822338317239982850094) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 16845045782) (lf 3416479) (lf 3416479))) (node (node (lf 3020251149) (lf 918839882200670272) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 7527172387765978988572) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425576) (lf 7822338327135587500096) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 1130538759554515012) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 140754334302278) (lf 1335429)) (node (lf 3154468903) (lf 918844280247222307) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 9298275991627431346204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 123158187999296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743115) (lf 3219847) (lf 140754334695542) (lf 95117487743115)) (node (lf 16711606453) (lf 16643981347) (lf 16711606453) (lf 16711606453)) (node (lf 65427317907527) (lf 136350046027806) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298276040562678857908) (lf 10402037768) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447049751) (lf 963859940924637212) (lf 9076861023945032040484) (lf 47832447049751)) (node (lf 4362592287) (lf 819750799357165614) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 105564659515436) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131228) (lf 882790748645785614) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88858040197222780681601030) (lf 1135001675037114412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 1135043455203901560) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 7527136372163099492404) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 1062939682415673380) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 138004279394392) (lf 1409392645)) (node (lf 4362461229) (lf 1144024264971190339) (lf 4362461229) (lf 4362461229)) (node (lf 44535523156041) (lf 9297933719155262193694) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503516619794991923246) (lf 138551887888456) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046280383705464964) (lf 1597475) (lf 140750776483848) (lf 7527046280383705464964)) (node (lf 499763) (lf 810733704497758236) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 7379481348182792060968) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672231) (lf 8255111176) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 34636696838159) (lf 819744752982736926) (lf 1153035866970128452) (lf 34636696838159)) (node (lf 17114325151) (lf 1144013271063314484) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 963864884029276204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 137999715434516) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1384489) (lf 1135002774548742190) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9297915703657241051164) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 139650057355316) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 137999850078246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 1130534363923857512) (lf 2617368583)) (node (lf 16308953267) (lf 1597518) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 819741998834958366) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 16643981390) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 112159850332227) (lf 9002758783581515202574) (lf 96217938911371)) (node (lf 1564827) (lf 864777999537930270) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 9150485872852442087464) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 1130481581190922252) (lf 2039929) (lf 2039929))) (node (node (lf 12953297041) (lf 774711505823563816) (lf 9076861042636729712710) (lf 12953297041)) (node (lf 1613893) (lf 1135012668878323776) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 7896026214343152943150) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 134150821412884) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1400875) (lf 864791188308672547) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 7822239228152575868956) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500509225) (lf 123157516910646) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 1130517868833275972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006739467) (lf 3244399) (lf 140753327317100) (lf 1006739467)) (node (lf 1098981675319574692) (lf 1008923975214694486) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 9298077834343338311710) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 136354475212896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 136349106503747) (lf 17180590102) (lf 14161436819)) (node (lf 4094009373) (lf 963862688898400296) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 7527055302971760164908) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 1130531059214909452) (lf 16712114409) (lf 16712114409))) (node (node (lf 88253503491431971867082756) (lf 878307491996762156) (lf 1153056760375722092) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 1179726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1008901980485697582) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 130852286480406) (lf 3547567) (lf 3547567))) (node (node (lf 7315234853) (lf 954868679756505152) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 112160655638556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020815994978472) (lf 9298077853035035983936) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506497) (lf 936857584546742342) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 1130531063107223622) (lf 286725)) (node (lf 103915460010125) (lf 1008911880586788928) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 116558702215196) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1135012667535769664) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3195253) (lf 1108016360619688046) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 1135024764781297750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134155184283858) (lf 1134993975838097438) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905641205973) (lf 139654889193596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190509573) (lf 774708756574732316) (lf 7674728330355460833316) (lf 46731190509573)) (node (lf 16980123837) (lf 819749699845537836) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 7822230229749414133804) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 1098963530625744908) (lf 1040507) (lf 1040507))) (node (node (lf 95119098552453) (lf 94568939372588) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 14228258900) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8265105211006091182126) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 747687708499165220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1062963871671484496) (lf 1597575)) (node (lf 61026049810447) (lf 954873085252239432) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 7527028273677414498334) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 9298276011418640646208) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95117487743109) (lf 3506557) (lf 140748628738056) (lf 95117487743109)) (node (lf 12953493673) (lf 16913031292) (lf 12953493673) (lf 12953493673)) (node (lf 135804116164807) (lf 6420241649148895789096) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 137999715434504) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 237595) (lf 10469531676) (lf 140748629147686) (lf 237595)) (node (lf 4228243487) (lf 11678122030) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 7896107278036934131756) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1130517865209397262) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 900815587818102830) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 6715326497336932417564) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 9298023803242437673012) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 1130538757407031332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 134150821412952) (lf 4630814725)) (node (lf 167130062766124) (lf 1008918477656555596) (lf 167130062766124) (lf 167130062766124)) (node (lf 1513262256791060552) (lf 9371729702649489375262) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 116561923440716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750411) (lf 94568939913260) (lf 130849266401288) (lf 25840603750411)) (node (lf 1007679) (lf 85771571281948) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 7084369471799921393704) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 138004547862536) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86441664369572064459407374) (lf 954852741804097566) (lf 1153049061109858372) (lf 86441664369572064459407374)) (node (lf 1581245) (lf 954863186225037366) (lf 1581245) (lf 1581245)) (node (lf 15101321425) (lf 9150539918246993887276) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002337) (lf 108862053597204) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7046766631) (lf 900827139937992756) (lf 7046766631) (lf 7046766631)) (node (lf 57730333810761) (lf 7527046286976412385308) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 9298023804341949300790) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1071947981182058534) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 140753058881640) (lf 11208351879)) (node (lf 64324987412501) (lf 1008922875703066708) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 9297978755151535980574) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867093) (lf 9371954912317672259668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206245908618) (lf 116561319952468) (lf 1153052356020912142) (lf 783713206245908618)) (node (lf 1400987) (lf 10604380190) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 963862685006020648) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583256) (lf 1130493675819008012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1008911880251736208) (lf 900827139132686376) (lf 1107999865461997648) (lf 1008911880251736208)) (node (lf 97926681115941660810297348) (lf 1117002668415320136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 7896071250339426730030) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 91269867290646) (lf 3195139) (lf 3195139))) (node (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 864776895597117468) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757367775272) (lf 900825483825446976) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424565) (lf 1062957274601717828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 1130534361642156102) (lf 548871)) (node (lf 846771849111306380) (lf 13087801408) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 117658213859356) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 9150539929242110165056) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 3252619) (lf 1108019659154571380) (lf 24740957888523)) (node (lf 16577388711) (lf 1144031966183538774) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 9298113863140357341214) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 108862054031430) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645083369476) (lf 878301993364799516) (lf 8707800041680603316260) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 94567664304172) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 819749695416352812) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 140747891376140) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 963864889196724268) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 14362476630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 136351119769646) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 891802896575283236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342675) (lf 1130537660848177232) (lf 1335443)) (node (lf 855780147877691534) (lf 13423370312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330887) (lf 6715389548831227346974) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298226494919463764140) (lf 13422411848) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 3408255) (lf 1044942872669356040) (lf 112711552868493)) (node (lf 16711590057) (lf 1135043458626453624) (lf 16711590057) (lf 16711590057)) (node (lf 135254830145746) (lf 7527046293573482151976) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975031351) (lf 138001863180296) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269907) (lf 1134996726765027356) (lf 1153052357631524902) (lf 1269907)) (node (lf 12953575583) (lf 900818891184865332) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 918828887218683948) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 1062934733740933134) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 1008901980485435427) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 8264852999531353325596) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 112162266251316) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 882796796832153638) (lf 3440925) (lf 3440925)))) (node (node (node (lf 107763146522757) (lf 3375457) (lf 138005219033176) (lf 107763146522757)) (node (lf 3557187603) (lf 1117004870861127756) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 7822230222052832739358) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913395) (lf 138552156323916) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863667727) (lf 100065222246435) (lf 1108015258624950280) (lf 43433863667727)) (node (lf 1564861) (lf 1134992877669023772) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 9150449844055423057960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 138005084798984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302673) (lf 1008895937332641822) (lf 1153056757691367492) (lf 1302673)) (node (lf 581699) (lf 1144014370574942262) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 136350985551916) (lf 17248821457) (lf 17248821457)) (node (lf 141304358772929) (lf 10402594836) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57727112224777) (lf 1008905283517022260) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 94568469331996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 112162400469046) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 1107976778201088038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188972292462395396) (lf 3342697) (lf 1130534364192292972) (lf 1188972292462395396)) (node (lf 11363716799950764785700) (lf 14228676692) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135158341) (lf 7896071241543333707806) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 9298276022413756923988) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059469) (lf 123156242235488) (lf 17180590100) (lf 114908697059469)) (node (lf 4362575925) (lf 774711504548495400) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 117659019165736) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 891797947766325260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 11275624488) (lf 1153051260938453072) (lf 417827)) (node (lf 112713432342661) (lf 954875280852942924) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 900815588220796974) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 138001997414422) (lf 3285391) (lf 3285391))) (node (node (lf 8633859947400709554314) (lf 1116999922186387510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 9150449837458353291292) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108474212521) (lf 9298059838636526469184) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 1098986071620747332) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1130538759688732742) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1144019866924613667) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 136349911810076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 9150548936441364922432) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217805837) (lf 3449251) (lf 140754334679156) (lf 42334217805837)) (node (lf 12953510069) (lf 15033983072) (lf 12953510069) (lf 12953510069)) (node (lf 65426915254295) (lf 9298122870339612098590) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618382004) (lf 137998104625160) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47832446984211) (lf 107212853329948) (lf 1153035864822644772) (lf 47832446984211)) (node (lf 1564735) (lf 1135001673762045996) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 864785691690139692) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1130493675953225742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 13087637548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 16644178040) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 9372062977818008420398) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 90170356072484) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 140751448006736) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1135017065582231619) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 7895981169550786134046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61030076637231) (lf 9150548940839411433544) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112711552966797) (lf 107213926793251) (lf 108857557303304) (lf 112711552966797)) (node (lf 2040001) (lf 756690508969213980) (lf 2040001) (lf 2040001)) (node (lf 53332287348821) (lf 9297933724652820332584) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672243) (lf 138002668584968) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020038606860) (lf 878296495940796446) (lf 1153030369411907652) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 12080775220) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621446814) (lf 112161729380396) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358887615) (lf 1107970730014720014) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486285992611741450374) (lf 13087653934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 6420223628153316507676) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 123157382692916) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 936839992360697894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 1062977065811017832) (lf 2617319431)) (node (lf 12148170899) (lf 116561319460942) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 9297969747952281223198) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662547) (lf 1008923970718318670) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387275) (lf 109960827043875) (lf 8707800028486463782924) (lf 96216999387275)) (node (lf 2056381) (lf 783713206245113886) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 7822320299542938452008) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 17180876808) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286289) (lf 1116982328389730334) (lf 1044943972181147718) (lf 1286289)) (node (lf 1630403) (lf 954868683783176256) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 98967723868206) (lf 942181) (lf 942181)) (node (lf 1157564759124410592) (lf 129752774836244) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 15637749927) (lf 1135006070465912884) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 95667980976156) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 9150539923744552026166) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 891820488761327684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989886728839174) (lf 3309933) (lf 1108015261108060268) (lf 1188989886728839174)) (node (lf 134702322573477) (lf 1135023667417153620) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 9371810767442782191646) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320661) (lf 136353804124246) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 1179715) (lf 114355115524118) (lf 1204243)) (node (lf 4094074925) (lf 900812294115098664) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 138549740404776) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 85221547114508) (lf 16712130793) (lf 16712130793))) (node (node (lf 1466531) (lf 878297596391964716) (lf 9076861061328427384936) (lf 1466531)) (node (lf 125908377247941) (lf 1144026465202847820) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 112161863598126) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 127553751547926) (lf 3449251) (lf 3449251))) (node (node (lf 7315234859) (lf 105558351282211) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 7822320292945868685340) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 7896125303430559924288) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375425) (lf 140750642962500) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 114359611883600) (lf 1597573)) (node (lf 3154436111) (lf 918844286085726280) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 9372080982320913285148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9371954901322555981888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 3375485) (lf 891789696731021320) (lf 112709673787531)) (node (lf 1581239) (lf 16643981379) (lf 1581239) (lf 1581239)) (node (lf 65426780905495) (lf 138549069316126) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 16844488712) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 963877533110681628) (lf 1153056755543883812) (lf 10256632915856606773254)) (node (lf 8523358271) (lf 864786795630952494) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 9150449846254446313516) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131196) (lf 1130511268139532302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120685952419553314) (lf 819750800632234030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035937878814244998) (lf 1144050654458658936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 7822284277342989189172) (lf 15638241445) (lf 15638241445)) (node (lf 3195157) (lf 1130533259848810532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 129752774836312) (lf 2483134469)) (node (lf 4362461225) (lf 112163272900684) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412365) (lf 7084333437505344225310) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 139651399532616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582794) (lf 89620667826204) (lf 114355115524104) (lf 7527046286980976582794)) (node (lf 499739) (lf 819740903752515612) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 7822203205952626606120) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204444672215) (lf 16845045768) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 1044942872669519940) (lf 10551816850382935736334)) (node (lf 1581121) (lf 864791193677463606) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 11543363628) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 91269867290644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2751782949) (lf 819754099167117364) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 6420241642551826022428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 7822284278442500816950) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 1044926383417786406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1099005862830047336) (lf 4764852231)) (node (lf 16308920467) (lf 136352529055822) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 7822239229252087496734) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 117661971955796) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 9664315459) (lf 1153012773601722382) (lf 96217938911367)) (node (lf 2056383) (lf 900806796556959774) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 9371846801737359360040) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 85221546557452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15100780689) (lf 878296496611885096) (lf 1044949469739286608) (lf 15100780689)) (node (lf 46734412161093) (lf 1144019868133081152) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 8264961095818015064110) (lf 843811) (lf 843811)) (node (lf 1157564758855778496) (lf 138005084798996) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 3020251147) (lf 864791194952532022) (lf 3020251147) (lf 3020251147)) (node (lf 127556839325892) (lf 100066027552796) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196222757368004680) (lf 136351656640566) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244337) (lf 107762542116932) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 140753327054956) (lf 5033271307)) (node (lf 1499191) (lf 14362001475) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 954849988058923038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 138553498501216) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 115460667555987) (lf 136352529252472) (lf 1108015258624950294) (lf 115460667555987)) (node (lf 8389107757) (lf 11275468840) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 7822203208151649861676) (lf 6241755165) (lf 6241755165)) (node (lf 17249018089) (lf 1062934733606715404) (lf 17249018089) (lf 17249018089))) (node (node (lf 88255274378863047984037892) (lf 900814494413422636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 136349106503758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 11677581358) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 138004682096662) (lf 3383707) (lf 3383707))) (node (node (lf 7315234829) (lf 954870336271843392) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 9150503880653881835548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 9371864829330008408128) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1130517868967493702) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p39340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442402c910b251a44040b985cb03ae06e414792f6a51b442c8848059069e170c94652fd843e0682946d0f3092a4a341c952fb843603aa97cd1092216016497bd115251a4bca97ac81725de0682678c2a519e14bce1a785bf09260e4a978c78100e94bbe42687d2a5db16142f252eb8bca4ba692f8864a5cf08840d052e58e364b8e31492e18aee1a4a96fc34d0b2611d41b344b38da618fc2c044b18962136c25952dd80d6480a96dc463095d4b6632a85a70b014b5e23b8366a5ab0154091800500e94b4e14192c4a5a316fc24f8392a59f4abc02c92cd90da01d4965c84d0f114b262cd86fd0bf14b1e34982590c614b160b592bea587086c07452c18f9e1e664478798a57f16dc03081a2a57b195437886d687370d5c1cd52bb8fa24ae643f87a6a56f01a41cf51e780d6479a95ac533095d4ace28684869a170f5c2ce85f28d3b1a746d382ff1a051a7617a82ef05e2342a34bc6c1244118c634e85690d2d18b631885670c594ac6334866b1c214abe2da85e4a55b16ac0cb52ab8caa1a52146c6550b4e1a52145c28d05160bb2954c7f510dd05fe0b4803f040205fa953c65525394a9604180bca5471c3c386875a8db3195434c46d58daa15c436c52a1865a47ea0f3c0e503ce020c10b47f3916a0b3440087f2a53f0a2445887eb912e1faa94ec5cd0e5e1b4a94dc4ad0da14a6604180baa52f04c409580baa52b11943304887913a221a949c08301c54a460ba81e700614a3e1c8928da4d201da936c05924d94a2e10d8646a51300942c052878b860e461a78390a50b0d3c0328392a5070954176528185aa0b9c107527f82e617442c0512380ae0164891527d8c921e02930c3b324c149ee93d8b3b0cce2cd293dc6690cd62e2a93cc0730f871f0c93bc89d0f0549d643487df911e1f7a939c5e324e30684937c64910c9499e44d87daa4c349849338072a4db0d3c1c8926b80e649a6407926791361e0290ec023243949961e583b11d65498e0f2822e8cb71604388865b09d949861a7816b0f96203c0d186a7072522862e285f48eeb22843ba88510a7d225617983408eef1ddc44a4365869a0d9292fc89b101d497626c84eb082d496e0b4817ea4b308bc32352578b8a17ca32bc7110cad49561a68589077a0d92929c64703ca0bb232bc65709d949462c483c10bc9493e3478720a49b0f9c27883fea49714cc0a540c38a6a0cf43a040bf817e006406152498a120dac20b52478e1e14c4367873ea48b04a419380cf0289490e345867b0b01490617f86130e3148fe42b88590ff948f627784bf0a7548ee386850b0d061c9291cc3310e81129625288370f7148de093853f08f204d2391c50f0e4548d638687210e4619542d085808ed300543b48766a46718241f752318e1e1adc39f84db0cc148be2a0872d245b22ac427522b86761d0a914c59d06f9489e2cf81d50bed48962d885e6a447162c0bf5221866e1cf290fc53902cd155e35a85570bc9487601480e284bb0974176521b8a12106a41fc35707aa17241d0476f8ede20fc26247438e1e1d0a90cc35502e20134018521788c613b290ac3d30f911e7e44e879e90f7226c43d43038606059a799cf331e6213b2909c5ab009a0e02405c84d1015484644e87c2a41f0f543e4c5c924151dce3b987c8811704c4045520d90fe20fa1cec3570739482e1ab839ea413173c903c5d70461480e1ab9202a3ff061c01847b5a3fe1ed2902c63304691eee3bc87ba8eff1dfc3da41bb8e1e06ec2e885d50e85480e2eb839ea40305cc0dd51ff915a213a8fec5770d2947ee0f28234a3f3142424248218a3613d421b877f104147de1ab83a2a3eb0d5c8f9c5d7074547c60b985d7037514162828449082d47be4038791911e1e428f6c8ad10411e8643f87a090eb223c43a51eb8e1a1c8a8f4c89d1009479e2eb81b8906b22b441a48238f5a21423bcc77910451dfe3bf91e5909e15028ecd19110a120e642c8838906f1ddc41b4bb3a3b231dc0ac8bb2a3b305448ec51e3901621343e351e18a1e10728efc305236947762f883e2907b1314402889d1079476e3f388970f5d46162b19185100547660a68bf28e7b1c3c39e51d7900a227443351d5825a04c407151d3863e0ca46b151d18cd20bec38b51cf8c0a18a2452c7e7112e22928e6c1e5046117f62b286d28bf717ec2b285fca39715c42bb8642a39315942b38642a38f1dec45351c5811a183c8da51c38b9a1b4a8e0c379091946fe455889ea37b46448d8c2f9236146ee14a91b985c208e28dbc17502ee0bb28dac1e5042946ce38683110c4a1c923ffc7050ffd46c638285010cd21c5a8d7d19b06811f5e3fc87ad91461eb23b2c7650fae078a8d6c1850612083a3f2c8a30fc946ae1ac835b09d946a605a818d042d469e1bc8030a34b09cc8cf51a38cc6121a8d0c255233f079418482eca33b049c2808134a33746443fc519996c2033c56f5197849a0a223ffc5010e2d192e3e0864991361f2a074c6490ade192a073c0e7004203a23bec77d0ffd21763b2885d0ac5465619d832d0eb1464e2318486a323228c450518f8fee463645687b4a31722cc3dec8590f7922ae45688aaa313023410a5187861208428c2c89b10b9460e45588ad0fed1ec628d851f19091dee3bd87b0a30304a428f831d02851516726843f1cb9150e2a284c70a8545fe30682e709d9) (ReplayFast.packedGroup 6 0xf8c90550a382e60a3c2ea81b49f2b05cc98f4f9380d6482a418c8a3106133c61a6858925ad21be01d8074908304ec0b3480f869e4de23e8c47d06cf0d341b3478982d6068a31dc16b0f4608a497a45578b9a4c6a1d1c72f0da108162d0930a80ef428c88583a3040a43cc03b81d1091e1f44884855722024a341e6930900ee16dc0b583cd03a21e2c3c487f5109a21bc3e992c503424b4c13f8221222a44442f386dd0dca444c95391168aaf01dc1e6817323ce09fc2ab90f30fea1e2c3d492d4840b428c88583a300ee176c0ed90f300ee0f340e880552612123c3e8910900d601dc1e681d11f2a3e4c3c587f5108221bc2ab91f10c7644542d986e30bca4bb426285830b0e443c23682048c77123c3e8910900d601dc0e883cd0f161fd42ab91f10436220c43785d70c76203c2a985e8901f179c03b463b80ee1b743729113222e195494e86d322221c9c2d8863b0aaa178a2abc89310de01dc13f828f222a16cc37185568fa301dc1e6834f0b6a016440783928f97161c37292ae8747428c88590e923e643cc9468077079a0744678910107461f443e543a380ee16dc1ab81d121b64ddc1d14cf180ee05cc8f3828f222a1b8c24b8cf0a3e743a41ab80770bb647cc0ed52e5806e01d2102d113222e1bec10251f380d647ca874c0772146442c1e681d10bb644241f090e903b64b9466c50e980b201dc2da83cd03a243a401b8075101e1e2c97987f5222a21bc9b65379892a0e4a9bbc5d70b9e440488892e782d64b9a86dc07700d601a4880937321b54dd60b9828f23cd4dce2db92fca6e301a48fb536f8b1216c42f1531f8baa4c7a9b6c5d5051e4af42f1858722254dae30293618e5e190a9afc6050e36189a954c78b2552178a886d2a90f15203e03b83b903a2203c3e8c89b0f024c2203bd0f326c2018488680770dee44542e0816b05061bf4889864f0dba442c24b86b5112221fc3e881a3038a428a03bc0772145441e93e806e80ef44349af807722160f0c883531389524c4a9b4c06f03fe4d9e3c48245109a1f829b2c5c9073f0d5c1cf5361a21a4d7c2e4835700ee0e949b09100a6c7142424340118022034a1cfc3a5073d4d86035839ea45f14749174873913a21ca9afd10900ee442c1db90a28f2b226c3ca487d911e21f2987c1ff0b1e0fec99e52c7a4ce0912402c0eb0fdb086c12247a7915a1fb416647678f4e21fc3c34077a21a01dc028876700d6440487990a3100a1b7437b86fd2216445488982830b82125c32786b51122224c43f87f50f0e1ea4963480580d2436c851806b2202014488581c500f21e0c3c4889d109a20143e992fd0aa64c3c883d107262b172498a535d82d6087c03c927d03394d6e23b8045021d4d6623c84c48ecf1d9c03b52fd82d6071497e53578caa1b423b3c7672202014487990a32212170c1a7910b092a0e4c407889b0f0243a401b9355838a01d23b3c05100ce442487990a321b6442c24a90e9006e03e43b38070a6a7166410647a38b7610cc1c847678f02226c3d1878b0fea20643c1889d0ece0d3c1c98121071e157c0648014a6a3033c936534f8aee191a03bc077214512360b991e689131224269848ca69b1344255534b8d8a12c29a4c5c725790e0e1aa8382a68f034c3cc8812a68b159c32353438b8e17d2933d2670f954d06022847701f20d9c0918803267f226c3d1532d86aa012c996533d8c02185a8c2c60123094cee24786d4a67303e409153378ae615d40185335869e0a0c96892f725df4bbc40b5333900a2274998c78300e94cbe1ab859900960f4c996c41307014c8e02a8074a643171c99053198822101427653158b3a4c8a989c4a709d94c2698c8074a51b01548794077a21a4a349848077262601dc0de85832607172c2fa4077a61201da97cc7cb11361e0403c51958c86156e35b85808527016497940778ab6154c981919500ee4c0c8ca85c9262901de880805700ed0a46148829305d9465699792f922124c0c990910100b201e42ad85530f1221343e981a104364652981d10f0b1e441c1aa932d0b924c0a996d32d22114cbe2e392f8a65b016488580790ab2154c3c587f510320e4c972c49521e54a3688692e525194c361e985f6a60b1fd4449485f913a217c2b141b982e606e2445c89b11154b9697285c906ae442c879930d26094cae3c180708bf317241e9859d0bf14c3602a834d007601c43c1889d100a4c32994d27700e14c9e40b863d109a2202972d109037a4b94989c1c522014b9602c834f02e6172c0dc90f304fe0a3c88a92d1093e203c40a889b10fe1e043d392c780e20014091407780ee1e2442687d30342086c2e4919584424c6c888420d8c0a18aa102d31325ca1c6c1068205258e4654176407980ee000403c5325844218f2991c3d30be54c860b981d7263f0a3c0dc531d869a00ec1b3531b8c0a191a98cc03721d14c5e2e28646a62b16649885313a5ca1c6c0f291ad0c614c460eb85f4a5c34b84313530b8caa1c6c349528da21a4a34885930b2202015c03b8783113a20143e483d3220e4c3e1a6803b261b0d9c23b90e8a617442c2e4817303ae43cc0dc805504fe0a3c03b91150f02125c44d87a3024603e487453098dfe445a983c7ad0f6d4c16883930387a60e7a93bd27710094c0601d92dea5ff05ac2e0828303454a36946910ca5ef05ac2e181a2a51b)) (q (ReplayFast.packedGroup 6 0xcc00b81bd219e07140e5912d223a172c02681b921fe4524878827f00aa03e403887830f0247a499f8123091e4f548b6883f22ba12548b853d5a19e4f2c9ea915ca7af0f5495b53d5a41e45b41fb8b9522e11f463e8917aa7a70f4c1c053d18dfe45f29e7c1d1219d4f362eb81b6a79716ec02c803508464f269e18390a78b433c9e293c7839644729d4d0cf074a0ecc1d693a8a78b433c9e281c522594f160de90cf03a245dc2cf85cb032a0ac42fa53c3a4d201c29e0c3b10bc54efe3c6809aa1d343a41c853bd86ca475c2f153bb807e07ec92d53b98b52065293ac24524ea179a9dbc4d1095d4ed618491b4a76702bc20c53b18b3e064a9d7d21110ce178a9d6c1fb27494eae23b8366a75345b48a4859d111d4e9e24a83af07254e962cb925b23c60d9a9d1c5cb0b3e06e40db81952342064a9d0c5ab03294e7e16d8214a73b16ac0c9476f8ede2052937c5b724dd4e062db81c90341107e02b81c925c9106620c84d5083d48de3979236a3a3170c0328221084647425cac04527012e465c88b95096e2e229abc5b507620e44409925f105221949ab539b845a174490051c1845a4702971d2e324c1203e031880ea73319d42c048458c9e4b7c35a884510114e5e427853ea72b14fc9c9c7f110a14d1e02f87a304464d1a9c8c1ed0b014e3e8eb85e6a71b219c2ef5379a4be4de29c5c2230c794e261118b22a70f475c2ef52418b9a49028f7c58f00fa01040ff809b23de0d929c2c5c50b3217d29c1c3f524a94e0623b8362a6ff16142ef537d8b9e47da9bdc5030909493602e924ca3cf1bd48f3526fa4de4b029bcc86525754dde3028870a4c3010493053738b260d9a9abc4450bc60fc49ab536d8b12226a9aec21f03411dae3b580d2a447087c91153578b060e029a6d2e90bcd4cd623b92d09ab735ec08e8d5aa65b171c3779356a63f154c1b2476b8f321daa2f4c48509c6105a2f3c5e90aa6179a985c07d0ed14c2643285dea60b17142fb52fd8b8e17da97bc53502954bd61f6808aa5df3e3c7c884eca3770ccc8dd52ed87ee0d92975c5990bed4b8e8eb92baa4df49bc95d52d98fee0d02919c085080a48ca968d2bb0b12011443391e906cd4b3e2da8390a583017410f85b703414aee2c485e2a5371b7c2f05273a5de4afa930c3f724a9493e2e1821f23a34744943524da5aa170c10f91d0a483472c3685237a3960e8a911c0d3258206828e8c8190faa06828e0c5d1036d1e863d080148743175c1d0517f8b920e8288ac5c124c1444e27a92368967173425948ad8baa4a6a451c1c526b922761dc92ce913716dc88948978b6e445231dc5bb0c7506ee0b981ba91231c4c8bf488f86aa4aea3e5c3b50f952216029937290ff015c97e487186aa4b62431c065266921861a792d090b305a491148578e0a4902426c70d249d212e21f924c909314248e04135824e04d209fc129027d05160948144830705a40c1417d82d205f20c0c169030104de093813686c30d341b04363869a0d8a1b4c34d06d1051e0948146828704a40a14141825205020d2c16b034906760b5819c87270d3c1c941a182d606820cfc16b033d1ca638387288e571c1c39548478e0a474238bc7050e2d0e3e1a7838e8e331c1438c472d8e0e1cb2400c3c124e5081637682048f7f20043df47b390021eca415c85910551fd642c88568ee31fd43b847e38fea1f8a3cdc7f50f351e2e3fa878a8fdf21343f74817909a205a3c9c84d0f25180e4428602903f221440f481b910a206a3f3c8970fcd1fc645187f08edb228c3b6481d91462072416c8ad10591fa645687e88fb321fc3ec484590fe22420f1c88f03c520a644788288f1f22743c7476391361d8a301c8710c05158e4318562908721842b144cf9096133a417c847099d20b642184ce9057212426747f1908a133a230c82f08c11fbe41684608fb320ac23042cd8fe20b323b6c7ef0599078e3ec81e2802b1db400a476b8ed600523b1c76300291dc63b88014a5af1c6c2d092e2a5ab170c032842507211e8e02f87a2a57f019497b4293876e0a4a95bc357256d4ab60b892aca52b1c4494a417f8b2205fa943c065250d492e096924aa4670d6491947238e1a1c8a922c529248948e63879238a4530d5491452278b96489a07fc12f01fd1986388866083df05d40f7473b8e1e1cea39fc70f0e7d1d063878740836f05cc0db41b582e606d21f7c35907dd04e60958138832f05c40cb419582e206520c8c1710321064e0b8819286ff0d541bf438586aa0e12306c7130c191c8638687208e3f1c3438f471d8e1a1c721d0c357074109860bb8260829704b40a547258e1a1c923ffc3010ffd0e061aa838086fb0d541be5247866e491a061c70f018547c603591f0a4270d5490951b38a1e46ca95dc40907010e362da834f25d60e32953c4630955442e1e0910aa203155431e42198ebe1a0c3ae41a38b6e05ac88081a28427084c1698218a53b01840b5933925764afa678c3c119e14a362e9920aa4e701146785113838e444a938c5cf241547ce2d1932ca3430ccc8d047d58fea1f528f3c72f0da9445e269934ca22b071c0b59225044249c2884c64f093e0a0c88443a38b9a0e8a889c16b044249ca888d26f0bc5443e298922aa217011492891d719e1442609187a98d6a4c143d45101a4de1792879c86d0bbd43a697485e2a1b7) (q (ReplayFast.packedGroup 6 0x3dc4b8912d0b8643fc4b690e500f113de8f4805702d600ec2c4876906ce0d941f484f708721de4417517d80ea43963c0925f20f3203c8b85075802e167c0ca80f7056222824b6c26501ee06f44b8896d225925c603391c092db0714867496380fa067406881130ed120fe3c087d18c92221232bc78b00f1160e2b8934e84d300dc1e193aa84cb43c4132826922ed10462d5940884d3026489690cf039200dc8728053220e4b02132c099225a433c132911d038200dc872805300de026489690cf04ca44740e080f70b8a00dc87280530f061e048f4864926ba04f42a985c322f645742cd86fd22e209a41d285f284d3433c01b80f7275645241e9925684cb439404c912d219e07140ec859f006e014c03787830f0219249ae855d22e2506c3cf90cf006e0264896816b21ca014c3b4807d21b201240ca826304f6043c23c917a827b072c2ca826b00de1f0c0c04099813245dc09e91490b3a03dc0eb93d1114104f604c9177219e439402980f7007604f48bd8265223a072c037878323d245c41e192de84cb075c2e8859f11420a9415881b9002e065209ec09922ee03dc08fc59b03ae1bf4450410b83aa065204cd0e50216104486781d100f21e143ef878323d202648788037023e44740248583032607c4867803700a625b457f8971048a053c61480c728361da208fd0cf006e10440e88079259621b43c0933f0f064844029907520f2162c0c0885904c6099413481f321fe03e432b86dd22fa0d2415d827f023e04f43d387f70682333232bc411219e07442f34099a19e014c86c807d21e2433c0e8841100f21e0c90890d9282e44748f480990822433c86c80350b0603dc2e88657229201340c993b5053606d232bc4110b124fe204cd1e9219e00d42c1878f032206540f8804d013245241a6858906ce042408189630ed1160e2c185ab0b521f448a4441181ee174441f90ce821703dc2e893a922ba01ac1cf90cf21ca014c0e8810b229200ec03991710f0647a467890f082174ea48ae90cf21ca014c8b880f70ba201ac1cf90cf03a2506403992cb10da179c36e8783242241dc372917b22fa074c88e81690b1621640c094170bc607c413190d90aba012c878841108da506c085836b2415104602585a7070a1a6420284110cae1cd48e55419a19e00e40e9911ca75345c486783b90b6a4ea4a0c541b81f243fa085c79f0ed2042c03d8133018150660de940aa82f162c9dd54158b5601341c2540da59621b42f353d58eda1fe41a053cf8fbe09128bcc5b5077200e4305c58b259907be30581ee9f27433c1d283ad279e17da41fc3a507723e4c8ae442f8aee159c34c40f7a2f220fc217917701ee43649ea940d223a504e2c585b1275e4eeaa07c03500a601caa06d40d0f0219248bc883f219e503c896941180ae4b9aa07d40d259621b49ea9179085e45dc2d8883f2576178c8a485830b0e01348bd827b03a60652a06d3d5107e502e03c90cea81301341c153dd80ea1e0c90893baa7ab10bc8bb93d5219d03de2179177219e03dc9eac3cd22e103de86793f5085e45dc07b911d0b164fbc8bc85b1107e4b34867538b87e20d9207bd3ef107e433c07b90e500a601d407b90e527aa45748bc842f22ee16c441f8781259621ec43692bb0bc645242aa858327165014213916c81ef01240b893ef27aa45741ab842f22ee20fc867808300d200c407b80ed252604eca0380750f02192499f93dd091e048487f5407a7ea433a9eec069219e03948fb821b0bae4f72a02c3d127f9500e2f1940190da4ffe9658078a59b4b342f153dda70244b29ead0cf00b245e421791770b6220fc8b890f125ca4ea69f08780a1d316c421190e8a74716741eb93fc885f433c9ea915d085e41ee1db9170885f45e49ea915d0b76433c02c883f085e45242ce907b225a08848e881a122da1f4c1eb92cb27fa01cc01a90d8a0f710bc8a4917927aa45742dd90cf275220fc83d907700ce4e8c88e93ff00724f748b653a3809a4e8a9ffc59d07ae4ff486c911d042607ec0eb8caca7fb012c447442fa2f24f548ae85bb219e01649d4883f20ea41e401d926d00e610a421784230f061e048b691e92422192492f933f25ce0e4c89693fd223a165c9dd840186ce0d9427b845f0802207c41753fd80ce172c867805920f641dc9d181d5003206e4878827f21fe03e408f813b27f703c407153d5a19e4f549fac05521fd4f569d4806926ca45e441f90cf21e200dc03787810c924b9c896878323d24ea49eb916d00d241ec83b93f522924f5486c93fb223a01249d153fba19e00dc2cb93f9a75645c29fac06924294e8e0ea93a2a7e716749e952e78b7a4b9a9d4d0e5219e45e49f9864927d644b40eb925f0f2a014c11193f501a601f486c93a922ba123413f85cb00d643fc99f90f101f24fde091848f23ed4fd6213843322da4574035920ea7e74fbc8678053107e4fc63c0806ea7df433c9f6c03721e14ea69d487a2a7d716f443f53e98b361be42f953e7a59601ba9f2c3f127c7165c1b253d78b924f5a9e3c5bd006a4f1a976c59725d94f8692f880f21fd4f7e2dd803527bb108c93653db87d618329d4d0cf27520eb40259148a7b317241e992c8a79f16748a453c784524f16039927d034120fe8bc90cf278a4f3c41f90d900924f1a9e7d0cf039644740269149078645c241fd3cf22ee) (ReplayFast.packedGroup 6 0x26140788986a90b0c741a04985825e04c44c189850061261e4c383f907ea3bb24c3cef307f63f6a49ac2e7025e0b74098812d045e25d44c48031130e24d4a428982931304b44c48985126e52160678f1d07f63b6aa41c2d505ce0854097813106aa26540185481a90206fc0e58ea8a9033e1c0e28ea4a8ff51fc0e681c71f0d51fe7cc81bf1f7d51f617382dd0c8e08bca3dc0f123a951d609781311dfe51d401881711f3a07ec16a82e7042a2652a3cd20b28ef0f4c0ed547585aa0b9c10a946b1f863bfc098812d06aa0d5c7f390090082170c03294771f3a07ec2cb81bf24b651d43e054779f860d5c80480650b860d547f380410ad604c40968193037a3b141d680730f0251d6324935d28e3068497d8f2ea8d704bc0988173006215aca358eff28e23e74a39c1d3032551c6a3681cb1d8951b61aa8fe70b2e01041ab90091d8a0eb4a36546ba8d651a2a37c1cd275e2162a36c05927b951ae0fe8996a8d315ac1ab835528d207fc4cb54699dda3bbc772858f032606f40ea8e951df600ec1e2805912ef16d49664975825e04c44bb89750061519e0fe8ee4a8cb04c409792191dda3a541e29402909b142c186884c8edf124c3b792f2a8c709ec0c85461812e04daa2fc4bf09822d9aa2ecb8709822e5aa2dc35b06ae12b2a2cc5a30b42120aa2bc4f3235e1c62362c5330d8a12baa2ac7eb0ff5514e38994518c1213b2a27c51d0e0e049c27a87f0a89b118c242544b86aa0d6420a54498cfa1a342c054478a3a44b4916853e8ae315c42b28698a88b0f8c1ed85c923ed44b6192912c8707169c1c180b30271137627184dd095d454e0a2913b8f6a14fa197c32f067a1d7a860d13b21820eb48a95443877e0ef48665441a27a42cc1e59146a87f0c4c39048578a26215a9f6c2d3059e06a49f6543d867650ee35f82378a621cfa119c23705b608caa1cc33b0e81051e1268146a86f17540da543589e6211aa19c46b01fd50c6195852b0e5950be2d281928fe71c1c352824d0fe61caa136c1f304d948160629204a85b1b0439f542b849a09baa14c4ef098214eaa13c1910b521694392512d8a3a44b242bc31323d513f627e8856914b19b445254258ea21a1439053e18a464f82a11c31f0e55508617d866d0e2d4fe628383110a5e1d1c19b91eb0e7e1d0430d93f8813b029c04e541f83ca0cec11a409d813a00c2a0ec4dd0835506e2959148a8330c443a885070e410ff61f383fc914b0bec4528716828f0c8c292811d0d4e051c144940b8fd61ee2a04c5a70701501e0338234a7f3173491a53f591561cb29f7c46701fd4fb606c822e90671ecc41953e18d461caa9e8c20f0b4a06529d4c46309594dce0cd8286a69f019c0185323914e1fd429d47bb815e085221cc7bb08714c3625e8542a4d30cac395918b0289472e31c872c914b229413851bf915e4644423517789f2199c38b51718cce1ffa8b6d1bf0e2d4576357872aa2930c94896c6a50e5544768e49304907320e445950ff87de13b286ccd010c72354a867c59f032141ee69f8e43012e300a4b6cce9019e330a41ec057076e170c03a926907251de62cb93ba873f11dc022883d06cd09962ce930c81ef014c037407b81ee09941cf90e522ba1de403d907b27de501c2e2896d219e01d43c0864921b2191c2b390f1857217ca83dc0f704ca0e7c872915d20f6433a1cfc39f074a25b4a05439f80f60e7c1e9915d0f02497c1eb916d22e2501c3bc81d7225a170c9d390fea1b3501c4b6826501ee086c116912d20f3170c0d0439fa292433c01d83a523961e0c8f4839f223a01ec0ec8778873f433c01d9171074a165c9d590f080f7433c9fa917720f2457487890d9223a03dc2e7826500d20e7c867803726464b2c4368781267e19243c191f7091e1de44b681d3225a05ac2db93810bc6086c2ac90ff01f204843b4813b00f603aa83cd0cf27da433c8bb83b90b6a4c8c3c0925f20f243fa991c96d00ea433a8e0c03924f2505a86cd0cf21b2457402c917712da45e286cc1790ef2099407b80692382436404181db045a4d3a8e5d0ff12da4c8c86751c1a2ee03dc2e7826500d20e7c867803912da505c3e392cb27ea01ca7c9d3ff0f8d1de67c990cf01ee09944b8912d00ae25b43bc911d007201cc3c19211238243948e590d92776505c2cb917707a645228e5d1cb04ca47040348083269f03b407252f18b6e495e2c585e2a3973e4c86780f704ca25c4896805712da1de488e803900e61e04324878323d24704872821b270206848bb855307a645c48a4826921e147068b8915d01ee09947c990cf0ef2447401c8971225a015c4b692f101ee09944b8912d0b863e4c9f0517b8a5e1cfa7c9c26501ee433c1d290e522ba0ee47c99176a1cb01a49384f9381ee17147c9477981ee433c3bc90e5074a49c48ae83b922ee17142cf85f6a1cb43c43bc90e522ba03dc2e7826523ee123c8678971225a015c4b6803722f645248e0917722e201d423b8787241a131436e859f0be9470686780f704ca25c4896805712da45c48bec03725ca49dc678517b8ef243948ae80f70b9e09948fb848f24e2433c4b8912d00ae25b402685ab07a606548bb917125ca1e1c906917d04f645ea8bec6e526b1439686790f1006e03dc1328971225a170c02b896d22fa43fa83ac47d26e51de6867826500d2457483a91770772)))) (q (q (ReplayFast.packedGroup 6 0x6e408f87e38b3e433c30ac29d0be911c61fd91ee823f17140dc82d505ce085427084e71f2a3d947d2811f1f2e12bc7d184970dc20a946a5424785c6139c7ca8d3280ff242400e801f05aa0b9c10a84eb09c20b7426c82e309ce224430a823112ea06f412381cb03a21f8c03f8fa108e2416a3f1c2e309ce3b9477d84718b3e172c7ca93d880ff1364275890909c2139c44882e705ba18541188975037a091c0e581d108e2107411a8033003a007c16a821503fe34bca41807f07f6261c9eb8fd680ff172c27084e700fe3f5c7ca8793895e47d203fc1ff025a30cc0958bc7024a163c987887710f21e4c40587e306d20d9403f83a524163a3aa41cfe328db0fec69b4d2f9a5e3f8c2c7930f07f60eb4a08c87710160d92697c1ff0b960b8c2738f951a5e167c9ecc5811a67518c3304d2f89c20e1c27384b51f163d947d283fb093e34ca238c01d003e0b8c273804d1dca3e642e5859d1f2a160433092c927b20e941eb8f8f279601da123c975037a0b9c16e86150462136427084eb09ce2244484801d003e0b5410a82e31d923a540ff824706ba33f40e68ec10b9616747ca85811d423b4433092c927b20f5c75884ad1d6a127c2118d3c848f3a540ff8e8b05aa0b9c10a890905ba185411a8ec9006613ac092812b09b204b420e8ead0b1e4c3c1fd887710f22f1c619879310161f8c1b4807f89f6031410d809b048e34bc03f831d05e614a40a287b70f5a1fc4238813492eb185410d890912ea3b24a088e94a8d348443ee541183fe09143ee887324224c3c0bf8cfd9d5a0134752497585ce0b7430a8231046a086c484803319fa519c4ba859124b64da69e787c499fb0b9c16e8615046208d44848131025e486410d803319fa51a49b48eed075a5042a34c131025e4864a34807299fb04c4097921919fa01e4a34c7830f0a47a43ef824503fe43667768edf0b1e09a477b4cfd80b20e94a0890d919fa4032a08c3a519fa3bba86cc1ff048a1f74439930f1fae33f62eb92b692eb00cc27584e109b2139ca339469048a1f84965807900de0e9402c946c8c2b25d430a90d91d4a0b541738215121233f4a338131025a520c3c287df28ca5042a48c51f22a5520e019806f00aa3d92a36d2b725dd51a62d785d70b963e3c7cc80590b0a0ee4966541181d63c5286ccea5037a52040e881b70b963e6230ac9750c2a06f4a4081cb039a06dc2e58ec08c2b504416a82e7042a24244ba8cfd0c02519c2c8817f0f8a21d430b83f90fbe519430a824504960884a3483f128ce04c409690d901d63c9286cc2d505ce085419f87150256138416e907b21b21d0c0dd87410d82153c3b05469826204b478c8fb701e20382a08c2d505ce0854484897519fa519c0198ee51d2a16440e5925b0f821924a34946d28223ba2a36cee50b2200cc0e5925b2422219ca3681d71df551b62d885e3079a3bdaa34c2d505ce0854098812d2922329aa32c223048933f6a338fa11d925194781803303962bbc0bf87c50f8e1e449658cfd01e203dc7984cfd9e0613ac26c8cfca8cb3c0c01981bd02fe1f1c96594651d9133f620d902b07f233f2a32c1bd09d6138426c84e7026204b407b8d3a99fb13ac27084d909ce04c40968cfd1866026c0638d3b81d63cca4bac90905aa0b9c10a84eb025e04ac26c84e70262486420e89751fd63c0c7648f5b07f607fc5e38d3b0316341408484851a6134ee65781c503a23f1c82d89a98b9606da4bac4d909d604c40979219083a242401982d505ce08544d48d3b1dda3a542c789751dd206dc2d785cb1df60744a324975838a25d269dc131025a07fca3483fb19fa34ec075948e9a7733f427082dd036e17543a18d3b0c7234baa34c1ff1d5a51a47d781b70b963f8c0e88cb4a8d308840e28ca6935304c40979219006606f40c589a903fe51a475681d31f5e51ae11085bd00ae499e1229267034151a60ff812b07f6163c9878cfd178e341443b822110160d941b481091e7e3a740ea83c51ea526a60de8131025e48640198eed1d2a163c4ba8ee903aa3bec2d8946492eb04c409682210b7a015c0d087d3259603ac49ac0f71db5242616a82e7042a04bc16e813128d625d40b88179243251d40188935121207fca348f031dd208c411089b692130d5c26c84eb083a0b9c09582dd1dfe41b47f3900928da08c47e182211352025c484546d8b7601040de81d51d8a415c1d68059131301cc88692ba92eb51ac16a82e7042a04bc16e81312906519c4ba823102e6265c0184975a8ce04bc0988975292626248368f9d04423f0c0b980310ae606dc0de946c931325d4098812d01d604bc098948f02e600c41aa8988a92725d4098812d1e06524611180eb1db5519ea4894671dfd520ea3582d505ce0854275812f05ba1364098841d06aa00c40b98231291a523c4ba949129063bfaa48c1fb03fe3e72a47d48f0446087c7e3548f89d6138426c84e71e320884799548d826204b407554839dd23b6c772821f03fa25d2a3ac12f0262520aa35d47505aa0b9c10a946b025e04c449a81fd03fe3b940b880310ad6064c0de81ff06ae3bbc098812f03fa3b9490c8eed1dd2523403285c31d2a00ec1d69488a91b15e42b9948b85ce0b7492c5489826204b4075821b2789521e93e8072a907064c0b8856b006124d616a82e7042a51aca3a948309b213ac20e893523aa) (q (ReplayFast.packedGroup 6 0x261e2d189869a6b12bc8fb4d058b661b8c2f24cfda7862182678c71b05ce0b5496b863117ef06341074987880e0e02484c12f02624cda1bac23101d5060e2b7862e81ef11dc671400d8d06121a005c00b1d8a002c16a82e7042a24240c18fe71dfe00cc7ab800d20ae07441e280f7130e0dd48364987a91a08b47478fc286eb16c49688477207d03de00582d505ce085448481831fce00cc77f800d20ae0f140e88f571e5e014c8be903e801b3f9c1ba8f9d01ee00341d283ad0f92402207bc59f037a07140c88fc30b9618540dc400d9fce0dd47ce859f1eae03dc3c1878123d21e7c324907520e200344c3900917ee3f0c0ea946297ef04c409685c310fe51c24c3cf571fce04ac26c84e7207e12145ca847707ee409c1ea8d25012e2fda006c59f001a015c7e181d5032240fc131935a86eb072c3bc87c72596261c82b8375201201641d68072930f072c3bc87c725960f14a07807328263cbc02b906d291a08b47e1437583961de43e3880b25964d94a0792ed1e5e4f5c81341839dfe00cc02694671f3a3b140e5818306ea03de07b903e9123015403740f780f203dc1db83c9079a3cbc804902727ae415a1baceff03961e0c3c0921124be496ca0b85530b2a415c83886fd207e0dd498a900886eb01641db8293195a0e4c83b82a1091e4d220c1cec5009a3e740e5803306ea0dcc67887830f02484492f925b02fa505c2ca826320ae41c41e990090dfa40fc14986990caa41da03fc12b178e34c46578109055a3412005c90900fe002c74a80331d7634d44c392711d6243641fd8cfd1d5a164474e81832422219c4488ec1039a16d41da85e291230fc426c84e72452224424350d9801601fc48482d505ce085474a8d35130e49c47588ebb03fe00cc86c8cfd1d3a060c3e2879123ea51ec74c51f580fa026a86cc4eb09b20d741d4841d1a45261e484800b1d2a34d427584d921b20d741fd841d130d43661d28cfd1d5a16441eb83d11d823ac40e685b5275e05fa4c3c3a51212002c16a82e7042a3a5469a8ebb03fe51ec74c8471130e2c3269ac1ff05aa0b9c10a893589d6136449a498782562f1c7568e9d06e634c40848d0502c60ac469a84c11a7124d620d8eb50fc70fe469b41838b2205e40ff817f030606f4a4081cd04d6174476092c91d99002e03f89090066002c3f18eef0b9e24d477d858503a2261c8fa87c724164b2c678c3a500f1261e019812f026248647768edf078a074477b8cf10caf195c406493580fe002c3f18eef0b9e13ac09784d90262483c20d893524323bb44c38edf23ee513477b84771c8d24d600589090066519c7728591039647d43e287c70fbe4b2c122821b291a24d23f1c00b00fe242401989771df617143f190d9076e3bda86cc03300b201cc3c191e924224364772859123e943660978131243243623f1cefb05aa0b9c10a81bd038a072c7748ee50fc606e28fad46724b63b928f7c059026204b4075822d1dd234be0e287dd8b865222005c07f121200cc16a82e7042a002c69787dd00b247bc4bb8f2b291a086c1168fbf038a170c0d094890f9a0eb49088fe302fe01347cc497780b216140e883b912ed47be02c80331f2647bc7f1804d1f32072c0bf93e70f8d47be1d684709f2716140e883b90b6a4aa4a0747dd80663e4c0ff900503a247bc3c187dd048a086ca4680f71e4147be2c284eb025e138426c84e7026247a4908817f25de48647eb83fb078a0d927c9c4eb09b2173c90583a507a210747c9947b23dd3e4e0ff84711f263f8c10d81d1048a503c96587e0a3df07fca368f1c9f27014c2388fe31f26074410f938124fa503a7c9c0531fc63ebc2c281d1036e4f740e98f8a9a5f002c0ff8909006634bc1fc8987204601340e88077282e1f143e387df2596091410d948d01ee3c92697c4eb09b2106c16a82e7042a34ba747c0570b6e5222697c1ff1a6d341e1d283cb21ca401243cc1cb023f3e4ca0b400b80fe2424019811f0b22072c9dd87c7259621e474781cb0b224eec3e392cb0f8a1e440ff80331a0e0e94037800b00a6026c1fc8d2e9a0f072c2c893bb0f8e4b2c3e2879103fe4f74a07800b01360fe44c38f251ffa0f4c8724879823e01fc484920f10f2072c2c893bb0f8e4b2c0198d071d1f01640374d0785aa07fc1738215202205e416a84d905c6139c800827d1e8e121c13584791a0d21e60e5859127761f1c96587c50f2207fc01988790136002c0374d339a663ff41e490009a670ecc1db901e90f3072c2c8803307f221e469983a507ae0f4c9ee80591ff934ce1fc81cb0b224eec3e392cb1122407c03c80f7076e34be79290e51ff922462e286fd1a1521e61fd85910b8a261c43c93e91fed21e60e583a507aa4f7402c8fd6823f01fc484811f10f2076444849758cda04247ae489183fe00cc16a82e7042a13642738f8700ae25d469783f107f622447c585f1090e48a2697c5c51a5e3ea437f8d0b009d34be27584d91a5d25d60de81ff05aa0b9c10a84eb09b2166c37e889112ea34be20d8d3692eb171468585f31f160e942c7933306c922462e283fb07f23e2c685807690f3047c0ff82d505ce085443c9481196921e60ff82d505ce0854275812f09b2139c09892190b3e1074a31848b196a07147d78f3f1f960fec23e8d3090ef04c4096822d01d5047e0eb807f0b8a07fc16a82e7042a) (ReplayFast.packedGroup 6 0x4cdc9ee940f00ae3cac43b8fbea66f0e941d692712009448e7608247266e4d842d785cf0ba2448c7df80730f0252243b753618c0a1694106824726c24ebc02988771e554ebe2d2820d07e2091c7878fe300e61e0c8f48f53172a40ea9b0cfbf12ea015c9388073200a1e04a3d85c30edf192443f8f2a832305c416a84d905c6139ca3a8191003e51242c0872126c21982123c605037a07140e58fbf1f3205cc2e885a528ea091c00f85808d77002c03782e705aa083c99b86bb0ede3bec01a903b275e06f40e291ad1f7e418c2e8897103723cac13f8f7700a6125c0388781267e4ce47a953afa66e00d49d785cd26d6419a9d7d03b026204bc90c8fe30b4a05c430284e105ba136417184e720c649ac80283570b9e49c401885810c86061c330873f090a3d4c38d84770c4e112c57d526b80b249ac14951ad837a07147ca8fbe938f1714321476f8b8a002c30282d505ce083c99b84e105ba271c9d7909309ce1714098812f05aa0b9c1079219001616940b8860509b20b8c37c84830cc21604321801f0df2171400582d505ce083c2d286050e8a189c3b791ad0bee4f9e22588f8a75f17142d281d90be9271e2e2800b05aa0b9c10785a50dee17d40ea86050b8a51f24bac2e705ba04c4096844b0c8e038c117476f825606542f88a271472271c4ba89128d7701bc005860505aa0b9c10785a5266e04c4097921902e23ab476085c5241e3ac475d93af006216040c38e9d0bea11dc36e86bb1d5201949ec8ebb1d621dbc76846bb8dba3aec75881b912e21aec74c8ed100be1dba9d7d20f275d4f663798ed4a75f3aec75885c50b4a138427381d90bea1bdc76884ab09262a0299bc131025e48641d29271023e3ac4756887987523aea08fc11f075a0f0c800411f9fae0edc7ef406f80160b9c09782d50262047c037887921b248641078f0ea1b30e9493890d9240f0f341e28fdea1b33ac41d58eac936b26d41e283cb1fb526d675a83bd1d5921e608f88791d6a0f1c75d4879879a0f2c80f406f823e0e940378879079a0ee477b90012086062c0e88f971e5207eca0b946928c921e6037811f074a3a547648ea503f60734a0b87c50fbe519474c818b1d620ed475d406f823e04bc098921900de3ab41e08eba80df04c4097921902e20e940e883c507723bb47eb8357006201bc0c5c2e705ba04c409680eb240e4ada037cf43006a3fac173812b05ba08d478e807d00a6088c4da8cc317ae26c40c58d5702021da43c1806e823f21e486c811f266e04c4097921903a2500496bd04326de3f7a747c035281e01cc7908057045a3eca43cc00b023e4cdc43c92d7026204bc90c85db20023a3c93852d78c0a16940b884e105ba40041ab85cf0b0247dc32186c70e7d21e608f9337026204bc90c8fdf21b2047c43c933725ae074401a805900e61e0c8f48387026204bc90c85db0b120d941f883df20a2153c22852d7a5ae002a787c5a31e1d4cde86c811f1dee4cdc7cb535fa406076a43cc11f10f23bda9adc21b291921e627584d9026204bc43c9219082e047c2ed901f1fbe0f8c1fb8e2c90f3436443c811f1f2d4d267eb91791f154cde0e891c12826015c02990431f7621dc79452d783a24b5c1ab812f026205c42d2921900623bb40198edf00f21e0c96591e910da41d49b792bb1e0e3c0c2d985b70c0a3c2c774865524fd4b5e09781311dde4b442da805924323bb401d8988a5a33b94777917980b245e2914c07d234f10cc9a350d9823e3aea849c73f0c85422e0e694169e6b0dbc018411f80160b9c09782d50262422c08f8e951d5a168c90c820f1d4a0734a0b941324223b2443386051e6a1b947668ed50e3618a279ac131025e486475281cd0bcd047e0e8811f1e693a3e00585a502e2181409784d905c6139c0988e8f07be00c42e7858126d6121433086fb19e13cd6a0680789e1f101c106411f83a2002c173812f05aa04c437286e3212648641078f0f023e3c1c7d191c12826015c02990831f963cd4147939a9e1f07447858fa52382504c02b8053210e3f3c43b8f36823f04c4097921906aa074408f82051e1e3ea48e0941300ae4b4208fc131025e48640e890d91e1e047c7d450d98e36168c1aa812f026218a4316857b234d424e26c84e71fde3fdc86c8ff2a117002c1ae90930dca1b8c91481d1211548a626c84e71d9a3b5476890d9890a0812847d08f0ba217347e7508fa10e17547e3508b8016424c86c803b0dc61b942c48783259647a4436836726de12e484585af0b6a16dc01d858906ce11b49148357211d422e965886d26de00ec2c4878323d20d9c236908b0f02497c84c92d72451422e843908b040a420a96bc5cf0c0a0d5c965886d26de1e04324878323d21624847888500ae068410d948d0c8a3ce43978f36a13301641c95093a132074496b8783259647a4436909324a14b5e84c90d983a201e284cc5891d2a42640de81c71d5243644008e9ca1b33e5476885b3270d426684c85b30b6e3b447548f9503a63a94a0b87c71016424a84cd10b1d39424e2db85b50b6616c42d785890bb643648478ec91da24dac76a508f80764c041b2836707e211b484c9083211e4dac84950998b424b44843935f21314b462d08655040a422c7e992a98c0a49fa914d0152032081480850d986ae3a3c51a8eb1202a406498086ed20213a3e1aa835707bd))) (q (ReplayFast.packedGroup 6 0x21e67db8faf1e7e0fdc03c878323d22e547dd41b7806a06dc7db8faf1f0e1de43b2d1e325d906de01a805700e61e0c3c092110c924b9c7d087791fd5062e90a803e809f0f4c87280f516c900fe1c3800d00de0b9c09782d502623bec76090231f7e00d40e28057007e416c0278fe32432083c7cc81db03f62bbc07a8d0727ba154ca44404f80ae071401a83f7077e01cc3c1878123d219241b2855310fe06849ad8f2a807f015c0e28035025e04c411092e70f9e1f4c3ef92cb048a01cc0fd83bf1f3248647f1400d809e01bc0068ec11df600fc82d82e7025e0b5416e8131036e062c11a8f2b04461d9443c9219041e3e640fd935f194d21e6037800d1d82013c173803f05ba06dc0c582350eca3bec795905b1fc621e49018fbe90f3014c9e38787878640ea3b2c1bd038a4f347df41b79ea6138426c84e707a212140db81c5235a1e4c7df41b79df60e941e88fe3207611dc0db8f99006a002c03c87830f0e47a49069075172a417c1f8876503e218b438d90668ecb04c4097835702e200c481d83a520b61d94a468f2b044633fc0c38cbe8ecb002c17382dd0462175c8fb848f20ce131436e8cf0836f00d40e593ac809f01bc006803f05ce0b74802804f00de0034760803f20b63bec098812d20760edc91480eb1e55003601f800b05ce04bc16a82dd02621664006820f243206dc74a8ec91d5a25845df8eb10eca075411888792452523474c47659d9216ec098812f24323ab402082e705ba17dc2fa83a524523aec74c948d046206e413f876527b23b423b2c5f50dba17dc1d28493108a1d9476649619d9204c4097921905ce0b742e585c90b8e3aa411882211d3a3b447588ead09c213642738ebb0956121423b84931b0106de745947b05ce00fc16e8235036e172c2e4948f23fa3a3c0e28cc2836f3a2ca3d82e7007e0b7411a8131025e0b54006820f243206440b8800b0b3204ac26c84e7177e3a3c0db948f12c200c40c6848523fa071402b8bb7197601cc65f8781021219247ad93eb1e2147f67748fc71f6648a478c4961a91e25844d581c51f8e3ecc2198f189d1f00fca3d82e705ba08d4098812f05aa00341078171030e0754018948f136d2efe0b8812f02620d5c1ea8bbe9d1704c409782d505ce0034107921902e2002c2cc83a5023e0d5c2e48bbf8062061c2fb47c9846252320c8c03500763bb2006c03f05ce0b74006804fa8f608d2006c03f001600340c8804f177e523474581610bfe523c59087c9023d3a2e027803f001600340c88bbf241e3a2c08f8d709d173a2c11e811f1a513a2e08f8dea977f112c3258bbe9a172c9c5ac8c2d847a2c4a5dfc2e705ba08d4593948f0bff172c2ff4505a3fa18a2027c00b001a166409782d509b204c4315862d0af215ec2b780310a0a1c8437f804f0be91416098812d27f614123b2c6fd2621141600585990c5615bc28281bd0dfa17d2282c2e7007e0b7411a800b0b3218ac2b78505036e523c6614505801604c409785990c5615e42bd8031001a013e0ec804e801b166426c84e7080e0f5c1be862b0c5a15bc0068d0a832300fc7648e950016166417382dd032218a4316856f0a0a1d9475482310b7a523474c807d00ba2efc91181bd28c652025dfc433241e3ac23b2c03f0016166474a81910c5a18a42b782e705ba17fc11a864b0bee04c4097800b0b3218a42bd857900620754027450585ce0b74282876512eb08d42ff476583ae17dc325c44b23a917fe0eb81b68a0b3ab476685931d920b9c16e8ea904620884a468e9900ba14147548ea529024eec32592e68a0b3b3475684d909ce076474e848b0bee11f42258b2483233ab4764859905ce0b7426c84e70322094c754823104420764a318ecd1d3a122c23e8d8484a7172c0ea85f5219e090e14e81b883233b242cc82d509b23a944ba819107e218ac2ff82430a0a3a940fd84e109ce075c7ca8ed11d4212bc75d84971965090e752859703f605a41a68ec91d160b9c092812b05ba04b47548231290208842de8779185a2efc3e087c50122192442e87df04861d940cf8253063a0bcc9ea49759d4a16bc2e585c91d525204758822100ca1de435dc64b0341064616a84d903221de4282c1bd0bea091e37f86fd0e4106462cb81fb00821f143e38791101647d41b28e9927ae21e4758403f8016181435d8f0f048e1664106862907e225d40c89337037a141474a8ea51d5a07ec3bc803f0f8a1e448fa88771d31141600586050b3218a410689750322483c7878773023e14123b9c039006a3b92282c131025a002c2cc820d0c0a18a44ba93371d1e112c07181bd03220fc4787877300b214147c58eed03f601cc78e87830f1e47d299bc5c509c20b742fa81b90c861d14a1645058ee6016400586050b3218a4106897503220fc478784eb037a3a3c282844b0be201cc3c1878123d2497c1b283630aa6165c23690991f2e123c25c8b909d1f002c3028599041a18a44ba81730b8a0b5426c85f31d1e1c843a286429d1f18a433a8a2f0b0106462e281d5032125d62e282d509c20b7426c864312ea17cc3a287210dde1cfa3b9c00b0b3208341f886050c52483c2e28f0f1fae3bbc3b9880d1e8e2e5480047738f161dcc8918f8f032206f4747940f291a3c82891c1cb0ef1091e00586bb1e1e01bc77d8ec11fc600d412391231f321de42cb87c72596) (q (ReplayFast.packedGroup 6 0xdbc9a985c502e204bc0988a4d0062061c132436f9d620e9c0208131025a3b2421185bb24522efc74c8827104a03ac8f4887b043644041b2424780fe3a5401f8eb100de00340c5800b05ce0b5427084e702f207ec1078247037a52040b985cb1f2a3a8425a8ed1093e26441328d3d08463b22123c07f1d3a0b541738179041e3a540fd803f1d6201bc006818b05ba04c409682471d92108c6588b0f03ae0dd407a424785aa0b9c0bc820f1d2a07ec005806f001a00fc0c5859909d604bc09886050b8a4d4c314925d06aa091c924836f1d7600c44c5847912bf3b5438d8ecc848f0b5426c82470be501fe006803f1a6601fa0bec131025a519412292fb1e4101fe006806f007e062c097813100fe3bbc0be81c503963ba465f8ee492bb108c781417d80b204bc098817d1dca48640c88eed00e61e0c3c291e910520d945df85531e0649b43f6c42523de3b6a0bec0590016166417382d502f200e410780730f061e043c291e924be20a49f18eed177e3c0c30293530c52258477492d50b86522476d407f80de003401f818b001613ac17382d509b200d45ca817903961d94107807f082e3f5c9a993df1fd501fe00687ed172a072c16a82e702f2083c4ae803f025605f45e38b0d130a348c07a83731a6201fc4af8f4682fb0d5416a82e702f2083c006800b00de00fc0c5859909d604bc095813102fa00c40b9857b118e241c4bf80f52492262c314895f039600d47d9901900ae1c6c9ee8595202105f616a82e702f2083c0e58035001a00fc095836f06f22c2c5e28d2501ea257c7a3810900f21f0c0be495f839600d4098812d00b24f7c9ee80730aa61e0c908817d01d652240848f3f1eb6069c9cd495d825e04c44ae8caf12be32b479a925c972b00d4006806f007e062c27584e109b2139c5fa92ef00b24f0c5ca4bf5801a01bc01f818b09d604bc26c81312432105c65d81d9026204bc90c8a1d026204bc90c81c517ea3eca65dc03500b24f0c006806f007e062c0058059026204bc90c803503b232ec6788cff250e0e4498f8fae99ff138416e8423084a33ec30285c5270a1bfc37b909299f713ac17384e105ba13642738131025a08c469d4cf1826204bc65fd21917e932ee02c932897eb0f6c9134bbf884611123f6c035001a002c037803f03161664275812f09b204c40f881fb0fda1e0c3c0878523d2497c4148b952432105c9a981d9026204bc90c8bbf088a108c7eb8f4728c641d48084bbf9fd63d6c83a946321052e5627584e109b2139c9778059172a075c7ca8f6510c23e925cac05929023e1c96a85c329123c524b0c3550b8a04bc16a84d905c6139c098817324fe00c41b789610be528761ed8cd28fdb00fc3f6805900aa3db23f6c03500e1062e275812f025613640988efb1d82408c802803507660d3c02c818b0fda07ec7cc9219082e0f747f18bf5143a023c7a9932b100b47a43b4810306c51fb677d8ec1204640140c58059076600d4275812f0256136409887ed1f3205c490c841707ba3f8c5fa8d23144200c40c68f531b560424038927706c51fb60c58059076600d4098812d03964f7c03993dd20b61e0c2a9878f23ea3caca4480eb045a3efa0c5c059076600d40978131025a0fdc7f192191f32072c0fd807327ba1e142a987df24da10944028f2a807f0034037803f03163b045df90230fda0f2481d47ed9df604c409792191f3207ec0e5835702e600c47a980331eee175c5ca889104fe1e1490087df0fd92efe037800d0316408c7608efb026204bc1ab803f02e600c401985d71fc60efc3b28f991ea63ddc5ca827f03a612325cac05501f201c43c0933f27ed1d961df876522450ad60b981d704c9062e01f800d09c2139c90a81d71f2a12bca22917e81ef03dc7ef83bf203d03de1e183c91fb5013e107862c807f00fc9b282b5001a062c75a8e95007e002c2cc835709d604bc26c84e702622e54302804f02e2486401884171d5a18ac1fb8e9d030e3aec24280f6809f002c01f8b950c0a00342cc84eb05ce0b5426c820f009e105c3154b9583163aa40068e95007e0b9c09782d505ba04c41188ec904422bbc90c83d3041e3a940fd8cfa95df3ad474a84eb09b2105c75683f71aed0ad60c58ea9001a3ad474a803f0b92002c1ab84eb05ce04bc16e84d909ce04c40de948102e2486420b8ead1d3a121475d83f708ee09941188ec9044235d2132c59905c6139c30293850b021bf437b866083170034097813103160714a408ee91f6e486401a8aef1f5e3cfc7dd83f7172a20343c58f6700aa01c20c5c00d007e1724005859906ae13ac173812f05aa1364098818b1dd2015c15a8265082e064477680730f061e048f4864925ce3c0c302862b0c4e083c77b817125be00c42c08f07030e19d49c24265856a062c7748057007e04bc098921907a609943b98f03176f01cc93e92e6856b062c774800d1de604bc09883a5077e3bb490c82650ee621e4781418b807e4d940c5426585aa0b9c098812f2432083c01f85c9001a0b74872931504ca03d411782b51a152bbe7db83bf1f5d21e602b910725cd062e006803f0b92002c2cc835709d60b9c09782d509b20b8c27381310316105c43c86050c56189c1078171006216040c3938512c319d433086f30e4121e601a887900ae01cc3c1878123d21924973902b1fd63d6c1fb8b952085) (ReplayFast.packedGroup 6 0x5c4c28e9900ce2bbc16a82e7131608545bd80511d8a3a540348eb11d52170c752817f0f82192449a80f110f524d674a8ec503fe24d25fac00d002e261474c806715de0b54173898b042a2dec7628e9503fe01a47588ea91d421384273812d18424ec4752817f0f82192495f811d095a32ca5bdc1bd27625202585d36b2469262e577800d130a3a6403480671d2a005c5bd8b0b03f6262c0ec8ea496f7166475482e705ba06f45e28ec9046208844138b7a978f1bdc2fa4bc5804a009c2e2826496172bbc00689851d323a840338ea900d23ac402884e109ce2e5476485c50c0a3aec256849516162e3a5cac221258e4b9a585c0d90c8d2bbe00689851d3201a475880671d52170c7508e9500a2009476081c7161608847648aef1d6a0ec443192e31da23ab42e68b950c0a21c4766858727822194324925f257e0e4c13f848f23ce3b525cac00d130a3a640348eb11d822bbc75a83b11d2a13ac17382d509b20854762841b03fe0fe41f08d2295df00344c28e991d2a2c2c10d8aee96172c2c7604b7b9d423aa475884e105ba0b8c2738ed1052a12d424f82831ab92c2e74c8b7b00ce3aa40e3805100d23ac42e181a10f9e1f7c5ca8ec50f9a48448458ea50b4a005c5e281f116152f1674c80671d52071c02880691d62170c9334b7b80ce3aa40e3805100d23ac42e181a10f9e1f7c5ca8ec5002e2dea577c12d135b03c407349859d2a003400b89851d6201ac754821f15de26b476081c725821f3c3ef8b951d8a2dee4c58244935b00344c28eb100d60b7406282e7045e3aa410f8aef02d63a8474a807d00a2005c16a8bc5131616645bd820f032a098c26c84e704f63aec74e84871d9a11e407c803d135a1e863d0810e96f74ec45bd4bc595de00344c28eb100d63aa410f82dd018a0b9c1178e95002e0b5410a8ec5276207fc5bdd481194d2bbe00689851d6201ac754821f05ba0314173822f1d2a0b5457782151d8a07fc6804aef930a3ac45bd800d00d63aa410f82dd018a0b9c1178bc507aa0f4c5774bc596f616644c28eb10b9217cc2e484e109ce0e6c76a86f3095d2efe2e7931a972b07fc1224b7b96f606f400689851d6201ac7548ec125821f348f481db05ce005c16a82ad1d763a744008ead07a24ab4909840704292dee0de800d130a3ac40358ea91d824b043e787df0f9a47a40ed821f1d2a005c75a9261048a3ab40f885ab16170ab40cb4985930a3aea4c5c1f1172926161c380c509c2139c75084ad092a261475a80f5084a2dea4c2c9851d523a8424a84e109ce0e1c2568e9505ce0b54096898b0436088c7648991042a3b140ff8c37019e34f24c8c5d12635262e4c28ea91d4213842738387095a262c4c884951d2a0b9c16a82151d8a07fc6a4499185ce031416e8235001a06a474a8051002e2c2c4c88b9583f650bc75249919e1e3ab41d48ea1092a13842738387095a349c4c8935307bd2c2e17380c505ba08d4302800d036606a475084951d2a01440128017004e0b5426c82e309ce07c410785a524fe06544c88627289219849b5872093230fc42038ead00820ea48fa878d0f22497c403931f0725262e750849509c2139c1c384ad1b1126161c380c5001a0664036497f8d7e12aa4b0c95d1dee20f624a883c92bb00dc76f487b825a068410d80e6904f1bdc9a147ed9fae108c7f547dd9df607ec7cc47c99f2a34d203fc07f1dd910f627584e109b2139c77781fb25dd0dd6795821f1f7d0dbe7c3821f1e29091e302931683173e1ca3f92c11f31061e17382dd0f9101fe0fd8f8a80df109410f89aa807f0ac49c2400d85ce0b74098812d001a00fc03f8ffd030e40ac03782311f6e03ac11080f51e4a10cc591406f801a01fc75a803f06de3bcc037818b05ce0b541ba820f03ae01dc0fd8ffd048e13842738f95096a3dc4818849f19650dd6006803f00fe3ad47fe836f048e061c81585bb00b204bc09892191fb60eb4039878124be3dc4407901e848f01640978131037a072c03b92191f2a3f6c7b89031075a33f20c3c00d00fe3ad4037803f031604bc0988187038a072c7db8cbf00ed061e0c3800b0c0a01bc006803f03161714323807f1d6a3ff402c836f05ce0b74123822f0fba3eda123c00b00de003401f818b05ce0b541238cf1041d091e302859926a618a44b0925c830f003401f807f1a663ad20bec1c50b8649b203fc18706de01fc037800d007e062c0058247087a05f43f083f71dde1fb41ba47e19fae016421184251fd63c7430285c50c8e08b46978fae82fb01fc0c3836f048e10f400683f100de00fc0c5800b09d60b9c09782d509c2136427381312432083c9a98375104e4bbc80681cb03f605f49ff87e0904f13ac27084d909ce04c40968059084610947d08f33039607ec075807304364d9a1bac95d1ddd0dbe09781310ee648640c84247830e00fc1238eef0766003403f83f1001601bc0c5859905aa13641b785af0b76170c2df8f031dd23c2c30291ef02e64dac31380f511c248d21b7c0592791091e01f807f07ee091c0c38fd70766003401f83db1c5d091e03f83f105ce04bc16a812b02624864107907a830f01fc1f8806f001a00fc0c5800b05ce04bc16a81311d2a3ac41fb8ead2432083c752935303f63b242118d3e80ff002c037800d007e062c275812f09b204c403f8e95048e3a9490c84171d5a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4a07807d0f0246646c044559d8a074482b819d1fce026400b806f204e4e8c0de82e705aa08540e593b11f39067604c8051002e067422a8ec50eca07440e590571f3a167c76f810a8ecb026422a8ec5007601ac804819d00a2005c17382d5025604c4039878323d248443b285530b6a0d9482b83f1244e3e74108925b0182519a3b2c09908aa01ac804819d1d8a00ec02880730f02497c7bd880f207d1156762803b08aa1aee7e18ec52012092481f44559f863b140e2803b033a0264028806f204e0b9c16e80691e5e08bc7bd821f00e62c843c080f31b0201f477f4249838a20f47bd419d9d8a0f0c81f4099801601bc81380f30132415c0379027088e3f9c2c4819d201249c48368455006601247628f9d078a073c35d836507e2092235dc06f204e111c7f391e910ce4dba22ac09920ae01bc813819d201249c483685b106ae111c7f38589025e04ac09889090172394c01892b703e23f0c0b88f2f1f3a0174114804703861aea223c04b08124a5a0cec09920ae01bc813824908123f9c1d5806f204e09242048fe707e2026482b8ec50b12074401d819d06c9092617382d5025604c405d80bf009208420cec03b00b24cca04cc06f204e04ac0968099241e4024762834f00b206740de800b27463f9c1d6803b01e64754797845507e2235c0398ac315be1e0c06488051ead0676005806f204e0264907900909c20b7407991d51e5e10cc836911d0bf611643a586f70e7d05f61d68390813301bc8138ec5241e402400693a31fce0eb40798b6080df3b1474581310eca3bfc0be804b02560b9c03782d5042203041f88f9d03960264797805300720d54748812505ba01cc3c187810f0a484432487df1052309c80484471ca63f0c11792c126ba087c82b8553033a092412283d303020934178831903e62f543d384f50f5604da729c12f026205cc0358030984f01bc7ce803903960264797805300e61e0492f8425249e49b43d1838f1f8616fc836848f20ee41f414791e682fb0264797806f1f3a1d9477f843b09d60b9c16a812b09b204c47f38415008e309c8048425074e084406080171d8a072c0be926d1f8616d42df9057264241da613c06f1f3a3f9c2cb804701323cbc76283bf00a6309c039878323d23d5c134903e984f06f40378f9d0382073c7e18f0720ad308e2cb8047114749e492d46bb8d76496a04cc06f0eca3bfc21d82e705aa084407684eb0256136409880bf0172012c20a406f8eca3bfc097813102e2012404c8fc3184e228c90c80311fce0d5c80480650b8601bc762803b038a5222037c7651dfe04c4024812f114605c40188357201202647e182e705ba3cbc117806e9147228c04c8e5318463cba729cec501323f0c45190090b86014461387651dfe04b40e280790f0219240d0821b198303b40734c23818a01b2451cf7b00d23cbc7628051184e02647e182e705ba04b4729822f043e07146118cbd072e330408e88a29ca73cbc61380991f8606f40ec9057110a1f4c9658073006e3d5a613ce8b1d8902667628099025e04c41d983bf20123f9c035921881331d9477f804901320144033806b1e5e3b148048425184e3a542cf810b1ef6402427084d909ce09ec7ab9071090e40fc256849508f2394a76fc03b04f63d5c838932920e93a56762905703a24024212843b07c23352613c1bd03aa415c2da928e81331d9477f804902e210ec0978131243200c41ab9009184e3cbc2128a23013207541ee4099826204bc0b887651dfe0124018835720123cbc2128f9501320d5c80484e109ce12d47bd8caf893e2962613c7651dfe04c4024843b09b213ac0979219082a2e8e07692968ecb02346578f2f1dbe3a5476281c50eca3b146578f2f087602347769057001600d402b80730f02497c324878302d613ac26c808d083604ac096806920123dec1a785c3257e0e4c0ec811d022e309c5d180910ed13bb6762803500ae01cc3c191e90eca32bc797843b09d61364046841b025e04c42ed92611fce4864909806907c11d967628f9d0eca415c1e581cf1dda3f0c02b91c09ddb32bc797808d00ce002a3b2ccaf1e5e02343b28e959f86019c00647659f3a1d947f38edf1d8a070474a4edf9d8a02347764e959d8a015c2ce8035087613ac26c808d083601cc3c0925f1d2a3b7c1c04e9587a6402481f85c3274e3dea3b2cec5006a1d92657cec5018a10ec27584d9011a106c17382d502563a54006821501ea01ac65790089e0f172c27084e70f9301ac3e44e959f8607140468e951ddb10ec27584d908360ecc1e583bf2012415c7f3859d27a63b7e00b800a9d2b01f40298fc31ef600d4a078e8f8f02087c6c04e8b879240fa6c0c16b0f2a19240d0819d01a215740898762995f10946574d5d8a56051269ecfc30392415a69dc0692919341e1d98d06936b16140e485e2931326d44c48fda9a6b40ac9738fb69a634034697cf7d1f8e20f48214d278a020c0438c4d25838a3f4a67fd24519fb463c1a04cf197ea32fe2138425201932ee03593cc9967140438c4cb1884e3c0a657cac7161e025c5b64bf589d6138426c84e71e4a3ccc2118f2096f704ac096816695df07140e88fbe931704b456984eb05ce138416e84d909ce08d457c8af1019e3c94799948f084601ac7904985a5a23bea49ad369211521ee1d993de82ff2bbc5fa81d9001a) (ReplayFast.packedGroup 6 0x3cac7bb877927ba48a44308fe30b2a416c831883da6ee417a413c7dd200a0f3480047dd87720edc81d47d19e2a1e8c7d04375886649b2114c07f01324a040968985196a30a40fd896d1e2901fe006809900d601a41ba81db00fe03d457f407f801a01ac1ba81db05ba01a4173822f00a2005c04c800b177e12d403f8fbf1f0e3ba41148fae896b0f444c3407f801a014403f905b1f423c0c7f58229878a470203fc7732502003402892e70fa64b2c03987d10452329c03f83c50fb90dd616e800d00d20b9c035822f00a2002c25a8bbf0f3202641ba88271e623cac78c936d1e39209e35d8781259619244368805110a4fac82d48059f7e3f1c9b78fae8f330f4432543758132002c1d2864b03221f441ba83c51f5e3da444287d3259622421bac7d103223bec7bb8fbf06ea1e623e8cf2b078a3c7225ac00d00d60b7403482e7045e014407a84b50fa23cac1e58f248fa302643e883cb1ee23bcc7db803515ed1f4677d8f771f7e0dd401a879980fa242225ac06900d6014404c84b51df63ddc7958fbf06ea201225ac09900a201ac0348797096a523c59187991e323cc476d803510f11e6635d84270f021f447e347979e4a3dc47798fb70d7600d403e8e8e8ecb4c6c00546bb80e6503c4ae464b880e484a25acbbf001505f62e786468133002c0de864b0d762bbc3b28431001a01ac0de864b0d761d942d28431001a005c0c981f1032a09ec577806700a2009c17384e105ba139c0e890051ea63bec7bb8f2b006e1e5c0be8455046a416c25a9063044602623cbc07d200a169416a84d905c6139c219842520b6408c30285d124fe19849b587210c4e0fc4203809b023e1e3c995476583a2072c7cc46bb8c9606f40bf8ec108620734752417d8c0a192c0de82e309ce2bbc0e881cb200a3cac7bb8f99069e01642d28431001a3bec0138017006a01f493f8195032609ec0f88f530cc203e4851821b01a61e5c3cc878f0ed2204c3c291f50abe05f403883f11fc60e94909464b8c9606f42cc88268c97192c16e84e10b8a1d0c3b286bb037a1664218800d002e065413d84e70b924ec426c8487107a17ec1a4875f0eb246cca0a854f07b520f635d81bd086205fc32585cb1a491d9635d81bd086205fc2e586ff1a49192e35d81bd0862003400b8599032a05fc3258bc50bea0a7469281b585ce0b740338235036910c602484308d7706f4a4085cb0d76192c76a46bba90206f40e585cb1f52192e2cc84f78dfe17d222ac2e705ba428ca038f948023004409144318b4a082c0c94249881a4a5a0cec2d509b218b431585a10e41045e09781310af215ec0184099893e35ea037c5cd0c8d002e762903f00de402402c819d1fce002c7ce804701320e9427084e71ef612b408b81cb00e9045e04c806f033a0f7c8048fe700163e742cb8047074a0b5426c87830f0247a492f930106ce0a4c407907108da41dc2dd859b0caa1bbc996906d0d261cbc8f5406f9eae002c7ce806f204e02641ea9057039e40fc0ce8fe70b2e011c1d286572755002e08b80170092002a08bc06f204e026408b90571d8a0f54804819d1fce00ec81f843103aa09247e14431822e415c218859f04f60652218c06f204e026408b90571d8a0f548048059033a3f9c81f859f074a41c49808803101a497c3c5829320ee171c7ab92e5037a2f1a08bcec5033a3f9c2ed817101320e940978131022e40241ab8e53006240fc69e805122fa3d5a08bc1d100b216d40ce8fe70076162404c83a50862045ca07926d0f024b2c219925f10da41b484c85e5091e1b7483e8f7b246e218403d4117811a02640ce80590b6a3f9c01d834d074a01bc74881251e5e01cc936800d0f061e0496580670c92497c4368f7b1f8642649b792c50932148408b84f6886301640ce8fe7007602641d2806f204e04ac098812d1dfe10c479780ef0176192c1f8806706ca039c7e18803088f086c41e4431833a3f9c04c83a500de3a440928059007601cc93687830f0210c421591e924be100484c419d80de409c0ce8eff01e6111a0cec06f204e026476283d720ae0744037902701323b1481f803507a2402402c83d720ae16d41d280750f02497c4078f7a8133026422a819d1e5e01a435d419d9ef606747f38099002e01bc81387651d8a00e401a8f9d1dfe16ac447476591ae06f43b28fc3033a3f9c04c8051002e01bc8138ec515e23bfc57bc07d043e2422578d3a3111e16ac0ed48d791ae3b12484cd8127e1235e06287651f8606747f38099002e01bc81382e705aa0b7411781c5043e2bc40798215273a519c653476588aa026403586bba0123b141db903e88ab06747f38099002e01bc81382e705aa04b422a8ec50d76019c0358f2f20123dec3b280f3042a3bfc01a940f00fa1e0c3c0925f121206a446b8c41186208f40b08c6a921332b49ce946691af0d3c02881ab0352235c3b4855f26a2268a46bc113022a3564067838e8ecb026435d806b20120d3c7bd80671e5e3b1422a819d1fce01440379027025a111c77f8035281e01f456f88d715ee1e0c0d5876902262d0235dcec5033a3f9c04c806f204e1d9479780f100d2111c77f80350d751d963b28f7a907b19240d047659f863b1422a809900a201bc813876501e63bfc10f8805806a503c03e8d810f011d967628455033a3f9c04c805100de409c09684471dfe)) (q (ReplayFast.packedGroup 6 0x138426c84e703e2029c3ee91e92422216497781251f151f769988709826204b402c805700a63ecc790822d01c11556024804b011a02642aa860b8f0601e22aac099001648442aa8f431f16162c0c0862b04d616847f74555a3d2002c0928f4720ea4044200c5a10c5504962c4834d0132049402c85b500e649b43c092cb24be21b41c984010e121c2c746816910b9034603f809901a205cc3f687dd201a16c42aa940126dd155604c800b025e04c47eb8355009600c42aa80510c151f76046809900160494095813100b216d493680730f061e0496591e92422497c436839312123a4c4ae84011fd61f7420988590a4307c406044018a4216d42c493c108020d924aece930a4216d40468099024a012c0248feb1f4216249f193c108030f9c20049098132002c219842326de45e446b804b00924d2246bc827025604c43c780bb018203bc447c20b00ed209e20684131fb51fb60b9800b025e04c40198003007600e401b87dd0aaa469c3c7806700620d547a1455589d604ac27084d909ce04c497785551fad1f7609581311fd615547d0478f825604c478e85551e291de607791d48aab104c0c9c20b0181045602b801700665222068c0d100ae0b9c16e823100fe026408a8193002e00cc039883f19f5064e08a80570132002c09581310326103412480c101de082c7988fa10072111e41f807283270454806809909d6138426c84e7025a40ac9268cc11e6504562db80570132002c095813104424b9c44d8b950f9e1f4c2aa858903e221f4965863d00e600cc060840d08261fb47ed40d180fe0264005812b02623ecc7e3805922f23e1c2d2820b0092065c060827b081a3f2c7db858721d101fe04c800d00a201fc0688067022a209c0c984471dd23ecc7b380350b6a01cc3c0925f101e3eea223c099001a0344033811500fe209c0c984470d7700d44ae4447801a014404c80730f0219249c08221001a02640338d30832700340288efb1f7e416c01a8bb6822b01fc41380d100161814006806700fe014404c8193022a3bbc7d98f6d006a01cc3c0864927024b4c10d806f2029045604c800d00a201fc06880670016181408a8193088e3b8c4b08ee8888f0264096803500e61e04324925f088e3d9c9c0821b1359111e2da800b0c0a218440784472702086c037904c888f18cc005908f1f9e4dac7e94193a00a3bec7df8f77006a170c431807320c61e04223806e822b002c302800d01a2019c03f809903261aec08a90051f7e3ddc431806f20c5045603f80d10326026497c809900fe03440c986bb001618140068067263601bc08a8fb31eda4b4c80a4115801a0344033805102291aee00680d907c22d920c9cd0720460ee47fe41158132045401a81930fba3efc7bb886320c5064e1dc80730f024b2c92f886d0bce064c7b38f71222a3e020c9c5af10c2203c82641159df63b8c7748f0b0772218a068c07f001a014404c800b01a204548028f211dde01f435d940f0f0219243ca92c11f66064c069821b044626448064773835a10f491a41ad89c20b7417184e70cc21c6c39f41939e420264777800b0d76503c3c0864925823ecc3c1878f006a01f42d2800d00a2009400b802705c6139c0d686050ba249fc3238643035206540c981f101360fc4313877920311aee1e586bb1ff906b67778f210132002c8068cbf1ffa1aec9e381ad23f91aee1d283c50c963f5a0d6c2230016169404c940f0f0a1f7c12281f128e50456068807f001a014404c81ad077216d43b986bb006a01cc93687830f024b2c8f4878f24be21b408a8f13101e3ca208ac00d001616940128017004e0b8c273807d084a10cc08a8f7d0c0a174493f86470c8606a40ca819303e2026c1f886271f061de6a24872f0cc104562da80510726123c0cc800b0b4a009401382d509b22184407908f0ef2223c8218fdf209a18142038114911f40ac818828f23ce40d23bcc199211e002c2d28017004e026417184e70b120d9495783f10dba074c0ca827b0ef2198495490868ef3009401382d509b2115491b8605246a189a35dc5b50772026476d8ee30d761e0492f880f1ded1dce2da83b9001a014404c800b05ce0b741178773006a3b6c77488850c761f4c78188170c0a0e4c0378ef709263c2a3b9c2dd05ce08bc00683b900a2026400584eb09c2136427380730f0219243b98f1925ce3ccc3bc8f370b9a10f479c4779a4d63ca23b9c3b9001a014404c80730f02497c32482dd05ce08bc3d180990772002c96091fd0c0a191c847926b1f751d962c48364835b3ddc7958efb001a034403f81ad00d910f6302872f0c8906b600580170fba48a482d85d10c0a01442d28025004e06b40f88193045306a432341ad8016181403e803501320b5426c80730f061e043c7925f013621841f89063022b2c2c31340d180fe0034028809905ce0b7409692810ee6209c03987830f02484492f8229069e06b410d822f035e06a40688f991df63cac7bb816927ba07ec03e87690aa6308408a839281a30d3c006805101321dcc03987810f2a497c2da8393087a3c547728f6500fa034408a811d12ca1d8a21ec09922f108a6802843d10b23e3a0d6c00d0452076c0d6805101321dcc03f882700e61e0492f87790eca45e43e84779801a076c0d6805101321dcc005807f104e01cc3c0925f0f0648440128f991df6) (q (ReplayFast.packedGroup 6 0xcc04c8faf1e7e3e1c2cb80790f0647a49d58fba822b17242cc83d521e24baa054c01726ca01fe005807f01520e948f99207015201fc00583a523e61e1c7f140d181e60922054c07f013202a40688fe3007608147df819d200a04942e1805700e604543b78780824b02a41028fbf00ae01fc0688fe300760264005812500e63e643c185a50416065c8f4827b1ea641d482f419d815208147df805700fe03447f1803b0132002c0958131033a005c03481251e5601cc7cc87830f02082c8f4864901824d741b7c3f1263d06761ab80a900fe04bc098819d1f3205c40248030833b01fc10280a91f7e026402b80d11fc600ec039878323d2165c0ce8f52840b02a403f80d11fc6026410283571ca601247a98f990b2e01e481d878323d209a2102c0d11fc600ec04c800b025604c48028059040a3e641058049018202e41f8840d00e6408c3c191e906ca03b42a98f2b041b1094936420581a23f8c7a9859700b200ec04c80730f0647a40ced3ab207504960688fe30b2e00ec04c812b026201cc611878303e247a49c580c081a30264005812f025604c41aa804b082647cc060929703e2082c7cc803901a23efc0b98e5300624014028806700e63cac7bb87830f02484492f925b0f4621842ca905b20c6423c41e40d18072015c03987830f024844324925b0aa621fc0d08f2b043603bc69d83e0815301fc005812b026202a40688125006600ec01c8037104e3d0c0608447111d049606880a900fe002c092819d040a1b640ce800b104e0d5c04c8e5310ee012c0248f1d1e863e2c02980730f0604f4908820d1fdd081603f80a9024a0d5c04c82051ca6012c024860a840b01fc05480d1024a067404c800b025e04c41029219088e01dc8158fb70b161552102cfaf040a015c1b78072888f168ca02436fa91e195a0cec00b0132005c028806b00d2111c25a80731f5e20fc78e412581a202a403f809900160b9c09582dd02620d740ce8125002e0144034822f088e10345df80c103e2082c0398c2306de195a223c4471f6d04960ce80d1015201fc00581250db31de47db80570db11de617382dd177e1de411746d98b6e1b62223c4471e491b6604c800b05ce0b745df9489045d04960ce858906ba034403f8099040a523c092805300e6195e3c092cb0c9221b49c08804824b3c64092855580ae226a102c0c523aa049407785b11f6e015c4c4419d80fe02a41ab8e530092175c035858901a202640059401040a3cec7a5936f081a3d6c30288771e223d3c0298d0518463d840f8936b0339081604c80a906ae394c03f80492802034400580790f0647a490887ed20ea2004102809900163e5c823820d90b216840f8820c840b01ac17382dd040a08d465d82a123e10816062936f024b13ac27084d909ce3ccc3bc902a81a302a403f8099024a034400b804b0092155410288770c1650049b78f5b0cae200496b460b9f16162c7f585b128050816025804906ae026400582051f163d0c78e858b00a601cc3c192cb242221b40c085e304d616cc2d88fef1fe61f747f542058096012400e80990cae02643058099280248442c4836708da026400592bb0bce16cc36e82051e763d840c082630cd63d742d086d8840b02642f386dd257616cc9b792110b120d9c23685d706ae002c83a8801110a0604131809900160b5426c904725ae081482648859f423e947d187dd8c0a19542d0927e840b1814318820524691f0e076812d2525155604c807900fe0344024804b003a04940548099259621b42aa87c3259621b43c191e906ae02640058faf100a3cfc30285cf20ea4aec7e585b30b423f3c32a85808f870264965886d25e115567c58f870b12062e2db85e281a30494054835700fe0264005812f0262394c06883f10826062c2aa80730f061e048f4864924aa3e2c7d78171110a00c4034878e8aab04bc098805100ae00c40b88f86831701fc09280d101520d5c729809902f2076c2aa807300a6062c03945558016104c1f880990f064b2c8f4886d24aa4bc47d7418b825e04c4028805700623c6407688c481a302a41ab8e53024a01fc04c812b0262030494b81f101a221643e392cb00e6015c02980ed1e31034600581310256030410583571ca602647c380570b6e01cc3c092cb0c9221b4442938125760342092c07f001604ac0988033007600e401b8f4308260492068c78f043634ea054c07f001603440548033007600e401b818b087615542098f428aab04ac09880c104161f747c5418b801604ac0988827024b03041058f3a81531554054808d0132002c09581310f860164039878323d248443f680c1031607c41058859024a235a3f6c3f10eca209a0c5c09900b201cc3c086490f0648448f4800b0c0a023409584d909ce04c406081f104162164092818b1f1605cc2e883550b460e143139243090d1f0e04c800b025604c47fe840d049203bc0608f2103e2082c0298f8f00e61f0c42c4555815202642aa878300e6014402c870980a61c240768f208aab023404c800b09d604ac27084d909ce04c48f492110fda155492a83f1018207c41058859024a4bba3f6c43b00161f761f091f28aab0264005812b02624d247eb8179041616d405c926d01da10943c740a98016181404c8017009601243f6855507e202a43ee91e90eca4d223f6c0490096005c046809909d6) (ReplayFast.packedGroup 6 0x104c2c081ad0c4d06de0c380510e11064e07b800b00fe081408b80031f66015c07b80a9001601fc04c8f8f007201cc3c0864925ce403430285c5030e3f5c2098ba32915061e01c80730f0647a409581311846061c9f1411781ee06dc3e183570152394c08b805700a63c6208bc2dd06ae02a472982e7045e04c409781b7006205c408b80f700fe002c99785c90132191c0c941b781ee01fc005932f06ae02a4729809905ce0b740288069045e06dc0c9820583b210c20dbc5c92635064e0db81931fb634d401d9486836f04ac0988fa11fd600e4611807303e21e0c06091e927c9064e0958131032607c406083f1036e4b9c3e787d310524b2c2228073084e00ec78e41b79f0e3ebc01c933327c5064e5ca8f8718463eba07bc0030152002c03f859901320b9c16e800d004e064c07b82051ca601a49e9820d045e03d49409353291e06dc5918cb11db5081604c80a9000600340c980f700a20094013800b00fe1664777803500e61e04324826500ce3ecc973900d0c0a1714102426585ce0b7479080f504524034678823527110836006807f0b9201a407a800d004a009c04c800b03b209944c5419380a2009c7fe8e5300d21e5a07bd25d07e2003401280270152002c03f859905ce0b740c980f70b92394c034822f01ea2c84a4786050c8a16041ba931481ef0034028800300fe02640058eef07ae00d403987810f0a192441480f6832749741f8800d00a2000c054807f0132002c1e98eef006a01cc3c087850c9220a407b85c50452019c7d98f6d20324dac97f901481ef014480692e7088a3ecc0338cf08007000c35d80f68007002c03f80a901ee064401c803b0006166404c819300ee3e2c1aa8413252e03b43c7924d084a4d1c7c38fa102e6172c30282058c86189c09e85808327002c03f80a901ee00ec04c812b0262082c12980c10172104c4138faf249a03b478e4191807200ec0958131033a06447c5840d032503de02c80a900fe0264005812b026212d410680f7033a103412480ef018207c410580730f02497c3e88c231e3a1e8c7f540f7841a12d402c8387015201fc04c800b01ee094c1d180730f02497c3e8820517ea33c43d1902a840b016404c80730f0647a4005812b026249b410285bb03e203041f8841327c63faa1d1c12d00ce09a2129c1d5086103de17382dd025a08c46608455070e49b45fa8cf101ee3eda106c4b5001601fc2cc80990c0a171410686270c520fc4206841303e2082c05782530016104c20685c50c0a016404c864704360e8c116855f184606a47ed8f1d084a2be21d1c00b0826026402c807318461e047d7864920f1094e02c80771f1601cc3c1878123d219241b2855324da10943238f15043608b483c8f86841b01fc2e2800b0c0a12d402c80a90b320264173812b05ba04c40d6852100e61e0c8f4864704361554117927f0cae030412983f1081a0e8c9f183651e2a01dc2a9820c87470d5402c809900e61e0492f800b0b3218142e28521070e3f6c3f0926d071e288c4b485bf091e17c47f983a31fed195e02c809900e61e143ef860b83e209122afc059013201cc3c19211070e002c92d8c230aa63f6c3f0926c8aab002c05480ed025604c405d8625017114860139288835b1714302857d0afe06b209ec60505aa136409e44b5801a002c03f80a9096a08a403385c50c0a016404c80730f02497c32486470c86086c83c8f6710c23f3c3978fd28453171430282e705ba496400680250b32171401386050b020b8c2738229270a148433086790cea042c94086288a4300942cc85c5004e18148ca42298b8a1814114800c896b016404c80730f060d3c27584e109b2139c25a85210abe16ec7818f331efa01f43b480f91eb5148602c80730f02497c93683930a423df424a90428a4310cc78984951e5112d602c80730f02497c324800d00ce11541c984b525ce3d9c24a8fba896b00340338d2e88ab16ec2e18fc687af009401385990c0a17142c085f30c860dd627082dd05c6139c35b873f27d2198215ac36523c6496a0cec3d7130d061e1f885208153005c03f82e705ba02a42e58187033a25d2134c0ed252508163c187812422497c1c885530b76496c7d0419d802e1f0c006418780fe02a42e58017001a007c00585990c0a067493f40a984d202a400b800d003a007c005807f0b3202641028017001a012c7d78fb3075a00cc7e381870b760dd478c42698152005c006804b00fe0264005819900ae047c1348187291e0ad43c0864925ce06842e1900c856b00cc03a4269802e003400e801f0b32081630285c50b0206760ce8605003a007c0d6c2d509b2190c09ecb0b035903de02b819900e61e04324925f25ce34d496a900c8153005c006807f001602a408a80570b9201240258033003a005c00f800b0b32026407b813d040a3cec0398c230f061e040f891e90c924f8c97383f126a63d6a102c04b01ee015c02480330132002c97287830f0247a432492e7040a09a41b28f9720860fc461181f126a5081602480990016154c2cb81a11f42086c00e801f0b320b5426c86050b0219143b9819d8c4e02d4314413d81ee015c04c800b1e863e2c9728879027a1e047f58fef0c9218142c086551fe6170443f94891e3902a603f80a9024b139c00b85c9003e002c27081d7056a11543c940a98152005c00680490096)))) (q (q (ReplayFast.packedGroup 6 0xc8d2820e8fc306b403780c28fbb0844139c27305d91f6629a833d0e851f5632085808d931b242c047d183d24f6a3e1c319235d1e863be83408f2f1ffc3c9c66309111e3e18e81448edf14443b747878c7e4f6a3b7c30f0edd1e1618780b7236918360f4860c8ef3047429281428ee7138c20a476f816e04e23b4c36b09111c2e17082168e13079410846d98a2204e235dc707245d04561d581148cf316dc4da465785ea515a31dc3b724d50ec61d890e88c2b16d49e042498b4e09222cac5b126fd03062c380c081531654054460b806e2242301c52b24d1107e1e6841e8bff0ecc9e545f1839e45e22afc0452755017602e935c8ab70d4c3f7455786a61f62230c35308c11556385860283c705b40f143a385fa0e8a15ac52b056909961928264833b0c040ce4553808e4f8a291c06520f113ae2d49462896b13e4a1044a587864c0222ac04520e9111e0e392c0887b018c4304439886616ec11186010c7904c62d28130881f01349ce440d8a2650fa1d0c06b0741100e02692ac87af22ac29582b507ab1a7c25743a389fe51821c1c4ff06821f5ca304375a42647cc107436f844650c215ac32b0e550996291915c84a714bc19b873e84930df42888382848f147429f42298a3213d429f420d9df23bdc2764205894a050a0eac07d007a1e820dbc53f036b48b439541ad8a6a0cf439f41ab8d12121a0d4c231046a020c9a741a185ea45da0cec501026d065e3128722832714a439f873b062e18cc21c814483231af42ad4187a54640e20bfc33d25ed04c6024820b032d0496201840f09d9045601d85890b6a01d444e87830f0247a492f836709724262085c057270103462e78642818316cc36f85e4815309ac0c04099a2220682028c6e50bc9002e34187208007002c17382dd0006014474c80a91d6a030404c8eb10b920344117810b084e4c6c764410b8006026475880c102fe002c99782dd00a20b9c068822f1d323aa410f8ead1d7613642738e9d090a11dc6bc40d18006030404c8eb106ae049472940998182000c0548eb500a23a6475d817f0132002c09784e109ce04c40968387084a0ebc9268ea902e603447568355009600c475084ad092a320467381ab0352061c6ad40d19d763ad41d7838706ba0f6c0eb8cd48183000c0548eb500a23a6475d817f0132002c76083c701823ac41f0842500be16d48f9839126f23ab2060c0031d7602a475a8ec1078e014474c817f0132002c095813106ae03447298ea9043e49bc9608ead0f9e104c3ef860b0181034675d8eb51d820f1c0bf801700963ab41f1926f24063aa2054c05100063aec0bf809900160b9c09582dd081a064408a822f046a064c76080a91d620d5c72984470066012475690d902163a7475280bf08ee07c49d240a98006064c760800b1d7605fc1da85b501a2012c05441938016014417382dd022a08d4302822f0322000c0bf840d1d7602642cc82532746483c9a986271d4a3ab475881f1008e0ea49d2847512bd04560c881150bfe04540b981910006014474c8ebb02fe02640058ec103263b2411185b1033a3ac42238ead1d3a0f0499a419d825e04c41c383b5086626ac6b7803100960f7a0c9c1151322002a08ac1910006014474c8ebb0132002c754821f00ba045475890790fa6205c0c98ec1076a18ec9798ec90aae3b420c9c00300163aec0c880511d323aa402e81151d6205fc04c93a31d5a0ea431d82471d910456754817f088e1de47568ec90326045476041938b120f0444d4191800605fc005801701a1061e10d8223043e3b244c88ea880a3000c0bf800b030e005c02880ef04910146001818700d23ac475d8ea100ce3aa42e180510132002c75a83af23a24e9c4318ec910323b443ea85cd20f2086c21e8ed4830f000c0bf812d2526000c076817e827b04f48008ffd07763f5a09ec13d1fbe0ebc7ed413d87520e9c80f41178b2e045a08fc1db19b5045e02382b481533ab4054810b800603cc0bf40a98b12002c20680990256092405f8033009207c474e8ea500fe4e943e3921108fa202c4338ecd0bca168436e8ed50e3602a207bc5c300ca192494581a08153011c2cb93e306ce0fc423692e080ff011c2cb925a8007002c054800301ee01fc08f819d1a6503de03f8003001616642e483a50be6138427386f7095e0e6a001c0a9001601fc2cc809905ce04bc16e813101ee064400183570b92394c1ea93d7045e17cc5df948f134a00c402880d105ba0b9c117948f1346269c03987830f0219243ca810b25ce1bfc7e9410b89d6138426c84e71e063f1c79989631ef9000e005807f015203dc0c8819d0006166404c8fd7022e0034013802500a201cc3c1878123d2192408580671f664b9c80686050b8a190c2c08647027a086c313836f0341042e270800309b213ac273800b00fe02a407b819d1fae045c77781910132003402880730f06484489192ef0f0219242cc8229201a4b9c7d985cb03aa042c30a81b4822f0264005812b0262103412480ef01823c841058053030e3e3a07bc003015201fc04c800b025a03dc08b819304a63e3c01c81ad201a06dc7eb818700a2014c1348f20836f05cc04c800b025e04ac0988355082600c4060805100ce07c40398f210f0a088c9e741ad822e000c005807f01ee064c1298f8f0b9605cc0548599013218140db8fd706aa) (q (ReplayFast.packedGroup 6 0x2d8a5c2c539172212f42608b849f9f328c2608c8e9f97068417a91ae95af2b5411e8ad69f8f147c18e87b58a821ed40a24fc399fa05127dfc32126e52bf657e84bd16013eee25e84b71c1d3ede28f831d22a53ece3fa85429f5f0bc417a8b1699a314642504cab99a20bfc6554fa9999e332c8bb8cd092eb22ac8c681e5066625d27d2cedf260e1de275dc6771d753c2e2858f0a84db049c084826d1dbd3d3e28592430e4132ce18087ad23220674659808d1e9d3b063358ec09f47198c3904fa1a52604e27cec5a90d293e66286944c9f2f14342424f0780323c1a071c019002e038a7cac6210d021c7a7c7c8c500dd3e2e2989438978b0cc41838bc50b36166438f4f878cba09827c1c24d05130c8c1444baf824e04a45d74f818a16120a112c2251da13bfe08e8efe9efb143418780b102713dee29992da9eef09347604f71860e002a266c2f50e31089617d88ab044a13348a44285843a0a1232dc5d30cb53c968e786051e49065e18881969edb093418c8ed528aa0a1a7b4c3110cea1c827b3c31105d93b8e771919c9ea7142420e8f5308353d962d286269d830be47608ede9ec346cc312872f0d961f449214f5d81120fba653c33d0e1e04b48db8ca723d53d6e014802301c93d5e35f92da9ea70dac22c4ca78c36329a7a7c60f0425196632c86949e971b3c96d4f47816a083a7a1cecd0ff13cfe32f846b04c13cee18886251d6a46ca79cceb50e3d3bbe19683051ddd3cde3528d2e9d170c7c745411182221cb279ac25f05d93cc62ba857b0c853cbe8c688ab12e93cae1778f1c844b09341124f298d0646ca781cf030ffd32c676f91c70969044618081108c2f32c430b400b8a16002a760c1091d813c962b286449e4316dc3c44267913e1eac17c919d04ce1ffa112c7070d4a089278ec31f06813c663fb88ab27c107e60fc87a69e2b0e9422c4f138a1e3c4a32ac6550da53c4e30f86810e391ca619b87288e47143c39187210c32187c9cc4271821219ac1384f118b921602785c6830e392c8e3a28b229e0f005c0724335866a492a781c6632325021e115808684db1eac3d787a70fce09b277fc3250d5e4a7c1324efb820204143b845058b42141277cc25b05d93bde2cf81949de719dc94a4eef83ca3b3445787b712e93bb602481949dd3183c20c4ee59d22138c92446878d0e19dc3ea4ee384d61ffa76fc2f909f6042409a48a58a0204244524edb8ff23b5618c83409d9b0c0428087ad23223b324bac32b12e91de619187789da3227c4234ecd833a471438c4ec98a0246fca0d4ec5809a4e82144c11d0a4a0a24a0581429d83476c1384ebb8d0e160275ac21504223ac602493b89d5b0d6c1aa84829a5f34bc3fb47d58c7e1f52754c5d10c853a96010801701793a86295832b02853a76186868f0a161c926aec32b1ab93a66284841d09c6122a74ac4270e591b5e31980c5046515de2bb856f0dad3a4e2318e9186d647e2747c5a10c513a362ea86d69d1704443964e5382ea05cc1184d818a621d0a6bdd40b0509356e11a823100ce4a4a6acc5a50c5134f6231850906d6120a635c8ab18d61c1c1918129231a22ac6ae8281018a1e9c0ee823485030c9429582b50502050a413c711104d34ee11a822f0ba206e20f7c509242d021e04381ee94931a143a2840c8ccb199442e45fd8caa17f43494a47948e29240184d358d120b22699c337285934c643385e0859b1ef41664d2f91560ad2112c32111561fa411287a69a4b466c3ff4d078a12105267dc5d30da533c6268848499cf139426b8484978f17145e34cc18fae0d0265fc6a708be08162928204996321d44344ca78e1a06b406185350b9a269257bc309031a2bda635c63328613186180919c9883030c3ec8c318dea1d8236cc3090db1309e86681cd21491fb630787ec9843139c27084ac97eb0eac85a4969860225a25d1c08d174525b6180850112d91cc636b873127512f5645085f5178f171c3a149ad935a429a5e2c5f51142171c39e4bbf8b8e1b4a4c5c5250656099408e898a976f0ca49f04ba38ef60672442c33b11092c8e36081ac96170ce48cf4af78162083a578c50d02712bbe35586ad1527217498449b5a86e47c425849ada14a070c86649ab8a12464a0ddc535067a06ea4d3c2f50e2d1ca63678742844b089439448858c8218fc44249a5a35648d24d1c33b0c8208c42ea87d893231a3c3b445278a4e472a088c7a1116904361cb84b0800b0444002810c9317462c0a1498989a6138c20e498784ae4fba447c177111d261618f91ae92eb50c49028d5c92db1c648e3819c92d346443d68501033a1c64046860f27692596268941c92c71c4c0f482ec8db302dc36c42c988c64aca112c2c9044a0a1a4b0c12f04ae467a4afc5010602257c09a48c581be23124afd1c70ffd25760c69298837706ec033817e921315949a248d785c20b4c1738876918b0374018466184b2198244eca93152e1602448c6bf221d223e12b8030910b0c248cf91b704b216023b9c50906d61dcc241487f886209f2366c66304f91b2636686c8907f08c441f823490f3012c1f14877a36e4e441764861863a0c64630483f80ce06e241ec18503b520a62908581005a0392413c25905d904fe08e813e903315a42b286d68e171c2c13e480585da46dc0f485808fbb0c243ee47ef80960e123f6c1e50612) (ReplayFast.packedGroup 6 0x404a0c5d2e724d101e62de81bd0e221c3403c818b04f63e7437d8ffb007621ba0c5c1bd00ae16f403c818b10da4b2c9308057037a16f403c92e70216086c7bf92d31ed53dfe7f687130e1e48547fa418ba40e06f40c5486f8b121c44386827b0b521a6c7ce846d0dba0d9c8eb91fc80f316f40de886f00f11e262f1910d237d01e602b92e70b560d542db878904fe1c4c27482eb09be135c38781711efe422432d900f00f24ab63c092cb24be21b48db85e7091e1b7436a4f7f80ae4b9c9698f7ea51f1b747ce520f8b561c4c386827b030a41cc78484130c5d21be43785bc9c8309ec7ce486f82161e0e10d920e8b7b07640de8fc1251e16f43c1922d0b9e173495690068f0707647f2928f05723b0c0de82ad00763f0402b87110e1a3e74830878300e916f6720928f03b23b0c7e08057037a417497387d3259616f44378fe48b7b3f0402b905d25ce1f4c96591c11dfa205c2de85ab280a40f4803880f1ef1390694781d91d863f0402b81bd1c82417497387d3259601cc01b8f549c83076494782b91f821c4c38780d103b206f480392c1245a4a247209064a583076480381bd0b9a4ab683288631ef1390680385c31d86409402b870f1fca0f7401d91bf214e1e04720864924be1e2435791b6a51f0764761928f1fca4a7e1e1903ca51f07647e08ec3037a4a3c803928b055a100a947c1d91d860edc81e528ba45a173c82e81f128d54a26388870f0da21b4c247827f24e54a16351909ca503153c8105273a4e646da93ec6f31db13c46389871106ae3c4293cc71309d20bac26f84d71fea3f641ab865aa4e300d401b8ee0a4df08846b8526d9f723ec47da87991f8949ae389870f01a149a68018fe1208a173c91652678dba494475f5261878a21ba3c1c78324bb40f48f484a493e716142f049efa07a0ee475f49e593e6279435189eea4b3496475f9003075a3f8292cd2591d5e0edc7ec525987520f0c759524fa49e3f841de9020a4ab1b742f0524f87820f1c7ee524d9a9e363c11e8e208fb709143ed87df0c9221a429185e10b0e3f3291bc7130e1e48be2e7864ca45b1c4c388817106aa16ac2c052238b1a11d41fa8360a42f41bc9b78fe8a42b1734322520f8e1e03a2903c5890b0e3fc2902c1c700ca0262901cb990c262dc28fec5b70bc947be5898aff04822d6204cc5b7013144ee18f84f32275479e26084ef048d22163878884a3c70c342839424a3b71fe43fe87ad23221fd48ead1130ffd473e01d858f06cd3ac613d8eb0a3970c248cf89630c8d42f626893a88f9f472c8e790bc80bb01748fa87910f9d469e8d39155226e0eec8ac51cfa26e0f0c8ac51cba396432c1d69144a3970ea41db90b2a34f469c8a283a722d1469e1c383af234d471e13f8649257d47160ff809aa38300d49aa44c5892a13128dfc05726a946de2e19284a35b0fec0209411261d469e89e83a922a946960fe807ea33b12dc1144fd38a3a3f4ca11519988b245a28cac4e309aa120a8bfcb6508862dc20dac51d036945f62848482a2f3208c29e515d8a06464a8abc309030a1c2a774c8510f5a46440ce8d27011a3ba28a9c7a10a8144ee17a9123848e1e863d0885aa23b3ecc3fe4f718ea63dc288ac33b0e7944462a1910fa47e3c72884c5eb07b1441e27a8acaa20318649ed50f18c3e1a2c39250e986564f8286cc2ef06813e5628c84bd0a7d394e17c8134822b016408a478786223e5209fc323027d149e0f6878681530ca42934043808602a2173c2e70006183c16a82148353394c0d447f3864a1fca422c6e11089435e0329108a19b0d349a050a780ca44524c3c373130e00c2847c2f3211d41c628e90710a7d429617f8716a1470bf409b4c2b8a3a147c6155093a12628ac25b8a26a12712ec25f8a64a11f330409b50878a3a147c5765083a38e13f283ec31d112906de28f832b036d41ee4288540a0f3175c2c04691890e1214348804b07011fbe20987eea0ef138c26a8486a0eb0c343924fd39fa622ca0dac1b50a8141c69fa884ea0db1474a1140bd84822c6200dc029003602f282bc17120ad2576184821112ba0852831c5130e49417e18f86ba84ab0b8412a883e95e30c2c578438385fa0e0a82dc2f3026d411e823913f075a455a82bc1750421413682390ad075642da823c3b9078a44ca821c4f109de37d26bac4f109de35d256acad515a540fe307800284af11ac12b47678ece048281dc4f109de2dba81ac30d0e1a04ac28982ed04ea1c92818c1fd00ed40ae0fe81fb21ad409e2779446a04713cc2778e10a02b1a943578e16a0231a9c87d4bfb89ea13c42778bfa9913404425e84c11911404664684b7192939ee27884ef1481398e73d84bd0982398a73dce7b096e39c2806c30d28921c92804c51d036d401628784148eff3f8ca4241418a3e1dfc0a04de99bd2130c70b41838aca060a800c51f22760502600c4f309ea13c46004ad595aa090456e4ffd89e613c45ba4805861220127d4c4f309ea13bc6054cab99563ea27f9cdfb1a3e0e8c5f74fefa2a2457c1dc90be9fd7168c1be47ef8b461fba7f3c2f506813f8e17982f105ea2f4a13cc51f2276050a139c27904e52b5e56b8adc85a70b84169827c9f770c240c7859b04220b8413e4e0b9f76385c2608e0a84af095c07f4fd78ef22cfa6fec4f309e237f27e9c7f50a812d8ea2f8b890986))) (q (ReplayFast.packedGroup 6 0xb5c26f84d709ca017410a93b1002e26a43778f331fda11c4837405d806a01442cf930505be0ba411a81ab0e2613a426f84d70e1a139430b85f71ab2489c1f885af03e21bbc7e48f33038a0172377d2291e3607141108cbc873f167c1cf861700a210c4389870f1d5e3a5c37784490896271c75f80410b3e06ac028871305d21c4416f81711d9616ec9148e9b1b1617d4414883f04fe3b6437986f91da63b3c24988449b171c3438785eb0eae3b62377c0510dde17ea1cfcec70b3e0e1c02884df09ae1394757858f073e3b3c6c585f50b8e120c75f84ab1da6398623a86e1092639826c5cd8b24fa3b4a6c5cecf1d5e167c1c381ab0e261c4426f84d709ca05c434f84831d7e12ac23a84931c6229944f7c5eb0b011bbe37f8ed8873f3abc2cf81ab0e221c3474f8ce71d7e1a4c36e86ef1da6124c1cf46178e261c3431341ab8c2e0e940d5841124b1076602884e909ae105c2188414835707641d280510bf6185c02881ab1d8a49620d5c4d709ca06aa0ecc1d90c2e3b0c80383b713dd076630b81d90772362a0ecc1d91d6539be9328eb707723ffa720ce411cde400c1d390209cdf0eec1d48ffe9c833f647ee83af1fc1185e30b8e6e93e7071c1108cc28c2f39046cb86171fca21ce6cb81710b561f4c7e08051081e071494546179c820e941e583cd1e1a21cc0e8861690e71b747f088730dbe0f1c825487389be0d5c0b884d70e2613a417585ab0cb6413a3ccc6dd0dbe0f1c7f84617870e01440b88fe1081e16ac916921303e21f4c2d785cf07e2185c822922d0b5e178402b921307e2014420781f110ce21944398649267a0e1c22387992081185e9368fc90c02185c4f94f0d9c820e1c7f080511d8a09ec7bf4e6f9c823abc1d28d971d86061475b8051081e16ac17482d70f324ff410a4e419c820f041e28ebe9c83365c94f8ec29c670eec81e4d9782e2167c7884d8b879a400a6b9c05524c125de21d85d700d6436a41ec03b27051f4e389871106ae41e20e9c70f0c8501460e980508c9b120c325c4751c65082e389870d1ab2189c10583f11d2e01043b245bd9d523b2a003c611000e217a157c5d10e261c3c212864d045a3a6a0ecc3b51d7d01e6388870f0baa1b42028c1bd0b7a014475580791f62067c7da81151f79067e7de8357078a1c4c27482eb09be135c0b8819f1fa2196c2d48fcd094a1b949c7419f8b661b8c8858f4080f3014475585bd037a1c4c17484e905d60b5c26f82df09ae05c41aa85ab245a01e47da865b0b9e3f4411881831f721e64a028215080609ec15782a71f9a1b7c92641839f7a0f2c91685cf1f92137c1aa81710b56135c38984e905d6196c7e886e32802489203cd22d009a014475585bd03b206f41c3805907723ef403c83e11f724d5c2118fc90b9a3f44371934d052501e60288eab00f200dc7a0407980a206f42de8eab1f7a0ee402c922d03b21c44386863b00e625dc7e892cb1f8a173443684071f921f2c0c192251f9a20f49474051857206f42de85b700a201e44328649033e09fc325925f10ce0f1c76785871d7e362c75987d3074a0f047938eae8fa73b3c13f8cfb1da6193c1ab8ebf23d205ac389871109ae1c3427281710fa648b42c08eaf090616941a684751d8e217c737861106c11f4e13f8cfb1da60ba416f85cf04623b2c3e98221072a35ca67dc7110e1e33ea6c5c70f00ca0ed497991b726763b4a3e9c2e905be1c3c1188ecb0442365c3578d8a833f067c95f821b04423acc91b8eca8c97014432585bc80f301442de80790c971b741e38ecf083f1b9475f43c78e221c3472040798b7a06f42f3805100f23abc2de85b7037a0e942f085851d8e192c75b8185878e3afa03cc0510b7a16dc03c8ecf037a3afc098c6e524a101e602885bd0b6e06f4388870d04f6499c7ce40518b7a01e43e691e9030a48542de80790c92219402883b9037a061433c87d32596015c8e087130e1a481c09880c11e123c3c83941318b7a01e43248865037a01441dc92af0dba015c0c2889b0cf21f4c96591c1102e46dc247870f083e3c3436a85cd0532485c0988f049e1b1c4c386807b1e1a3c3e1058d58883f1c4c3878643251242220c2c5bd00f21f4c965864910ca01441dc841f102e46dc2478057037a470433c81850f963c249079268830b13a426f84d709ca49540c29041026208320c2c6dd245a0e1c2de81d9037a1c3c14c8185241e1b542c386df0bb2185403d8f0f206549a60989072a4ab16f40de85e6883f1c44386827b1f3a1bec20f905480a301e432488650fa64b2c3e691e90b7a16dc0de87110e1a014492a835d258a09ec7ce86dd0df6107c81092690796489220fc41f1ec54b162d583550e2613a417584df09ae05c40c585871efe404c82583cb0cb6179c371909080a3014492ad215240e015c92a926125833fc43728fe0a4ab16dc2f052158e221c3413d85a90d363e7423686fb1ff644362c483c52639014621d87110e1a01442c28f7f04f63e7436e85e7074a0f34325904080a316dc388870d00a209ec92a8f9c80a316dc88687990c96404c80183a500a1443679383a507a219e48054f2789ae139424384108317062c1e585e283171c4c27482eb09be135c7ff902f0cb64a6c819407980ae16f40de8079079a0f141dc818a888f111c973902d1ffe43947934f7f8b0a161c839902f0f32) (q (ReplayFast.packedGroup 6 0x47a44338595239240b20e9cd97204a16dc0b58589069a0d5c0d5871309d21c4417584df09ae05c432d858120663d342e7864f08aa4614816405f8e221c3431b405d8dca408201fc39100ba00fc02f902503a23ada02fc05d03b2167c30b859f072200fc02e87130e2205c402f85810b963ee40e28eb680bf014400f93b10722017481481d3205a18042dd805f0b1e0d3c0d582e905ae135c38684e5042a40e437f8eb11e9a122c817847d08aa29dc45d882914e5074e38985c503a50e46389870f0722271c1c8805f08720fd402e81d90d36416423885ea887301740ec8387035610e22f5c71305d20b7c387864301d217441174471807e01444b88471098b07447554471838e00fa1c8c391070e017402f81d903561c4c38884df0e1e13940b8869b20de0fd4238905d0b3e29347288e2d0b02171c2f590891c9a1a8c2558e4888e3017c1c8805d03b21a6c83783f5070e06ac2ed843987ba38b21c8c05d03b2017c1c38391084606ac1ec8e2e8723108c389871102e2167c21c859f08461c4c38685cb0c4e11c417482df04620e42238c3f51c850e467e28361844235fa02fc05d03b21c4c38683611fca167c238805d1fba017c7f6842300be3fb42dd81ab098a220440b839100b23aba02fc05f00a225c47d8803f038a3aba262c3611fca167c0b884c50b5e17142e58fed1f62180499244c58e261c4421cca5d0b01017e1b08fe500ba3f740d58f1f084a017c21c881280bf017c389870f07221e8c2d786431fd910e6389870f10fa10e44e38fec86c3199401fc03f06c111c63138fe8807f00fc02e81ab00a21c4c38881710b3e13142388ff50b8e25cc2c044c59fba1c4c38889670b0217147f6842319a911c62cf80510e261c440b8820d00a206ac01f859f0e1e1b7467c93030d4a1a8c9398fb0841b25cc4f78cf4807f01740ec8051007e11c41b0859f041a017402884c519ce1c4438686fd0d25131626b84e5091640bc23e8cea88e30fd4672436180ba0e1c0d5805107b2336a01fc05d03b21c4c386803f022b3d94814403f841a01740ec838703560144389871102e2339c01f85a908e20d8423b8cd712d604521b0c7130e1a189c820403f841a339c02e83870356014401f85db07b2335c23b847d209500fe1068ce700ba07641c381ab00a200fc354847d19ae0f6434d84c4807f014416b84d7011a0fdc09c8ce3177211f4084907306c2418401f8cc48d53014483984311e111a6e389870d1ec913162cf81ab00a21c4c388817120e613142c085cb0b8a3f142e1d1d120dd13164b5847520810d86842842319c1083602e81d9070e06ac0288f4d143a01441fa83f71eb210c47704115a212160202ec7110e1a18dc2e185b506c208340d5920700ba4b042f2886524be203c7b5405d841a139426b84830b860d8402e83870356014408a84c508ea3b3a2e1c05d1fca0d841068387035601446738f5508ee13161ef8cd686c31c44386863706c201742e18fe51d8608340d5906108ea1294404920d098a3de21b0c05d0b8608340d586dd08e24184370906506c23d522e1c20d070e1c4426f870f09ca170c36e86e50dc611c47679091039222b47e644718b5211c22e1c5c30ccb074475745c38e221c342e186378b5209ec673869a8b8716d42c481ab03a23b3c74f938708a910f60e88ec6878f124c7e843619fca164c1cf8fc100ca170c0b5834f09ae1c3438784e508fa115424588030c92497c1b091b7250e1734247905d0daa09fc0d286390c6e39c43328e72873f1c4438783638baa0a3c36943618e221c3c36886d3091e0a3c8db8fc0841b083402e81ab09ae139481e8fe1209e16d41b0848320960d8c7a883870e22139438784df115a3ef4032845508fa200c324925f250e46dc24792410daa411413f81a50c7239b21b1c6f520a90d8637883c6800f162432786df0bbe219c8f48887221a0d9c1b0866f000e3b1a106c20d04871c3438783490a9e1d72106c20d00ba06ac389870f20d642347fd858901d2190c10d85d1240a3f52106c363041a15942df81ab1fc2162412186dd0dbe11c4825436380ba40f2106c5bf0d3e01741c3834f0356137c272903d1fc212ac2c4820d0b52412c36f82438bbe0e7c432420d8b1206ac028871309d21c4426f84d70e1a1c3c27281710b02090c82084310c4e08341f8804106ca2ab454091e90d464e32121c601117a2ab454086a30d522a4a02ec05d0b3e06ac121883f08e20d8c7f0904b1ea21154401839fa4be10f47ba436384860e7c0d584930526204440a91e9241a0d8c37084a50ddf4d647a24363873e090c02e869f107e167c2388293102247a40d58ff106c611dc7af43638076473c1b186ef07e2185a41fc59f0e261c440b885eb0b02137c1c384e50d3e12ac5408493093e3dd2121c05d073e167c02887130e2205c441f85eb0b02148400f8ef70dee090c7e881c512e520fe1cf81ab107e0e1c38884df0e1e13947fa85c7115a21147d8483f8b3e01449a1883e908b0714944483f89ca135c2cf847109060e7c028904f212211d42fa85cb19d607147e848298cca200a377c4e509ae120c26f8387095641cc7f490411cc201ea238c7110e1a339c349405d80ba06ac5b2405d81e203cc028859f260a0b7c1748235035601747828edd044610cc6b7405d80a2167c98282df05d208d41cf81ab09d2) (ReplayFast.packedGroup 6 0x16ac0d581711d663b3c6cb87d30b9e3b0c7558ecb083e071c21e927481a30e1c21d8007245a014476284d709ca03442e583e1082209ec24340d18356001c91680d1022a01042d780510e1e067c2e290591f8210c493892c303a5067e0208051033e3f147e484310bfe3baa0cfc041000e48b42d5805103561c4c3888171038a4744837905d0862171c0cf9089006a429c1068cda822b0ba416f8eab1d8617141188ecb08460d82068c1ab01a204547558ecb038e474208ac5db070e001c91685d9008201440d5870f00b2074408a81d900e600d40cf84310b8507663c091c72559067e8e88f04822b01040288fc51f9210c443d8eea81a30104003922d00a2173406881d1022a3f147e8843124e218ec7de411583a201040b581ab022a46fa0b5c051006e49c42188f58822b1e0432487830a450346003922d0b9a18cc1a780410b5e01447628263081e07c40d587031d123aac769816b038e09ec7678e9f0c9e1b7c06085870fb6219c432821d110e217c92f86710ce646dc94384f908e612742108555105d0106003922d0b5601440b88041022a067c0688eb2833f3b0c17482df0fa6173c7558ecb046227ca068c007035648b402081151d8616bc1c3819f1d5603440e385cd1da6218c751419f870e04540208007087616ac1aa81ab0e261c4493f8ecb08460f847174115800e010491685af0356365c2e285cb01a33acc7658eab0c02108c1109327250d026625686d48083183c21d8051000e103c0f8922d013221cc06883e1008103462e285c70b96034407f84df09ca12ac7da8fbd08460f1c72c40ff80ae07145ca40d189be1394255900f211241147e481c5092633ba04cc60f08760144003840f03e248b42d581ab02e2176c2c2804107c21f4c2e785af05d20b7c386870f03a208c467c8cf70bc633a46618869065202a43ef88b504961df47f34041800e014427484d709ca484c208841b1d624d8a01fc2e905ae0852003c03f0082365c4bb80068083034401f8d970082001c0d580ff0b0a04547d880570132226c10d92371fd9045600380d10356010401f8d9701fe20f48f488670cf207440cf40ff9fca3f0401d858f07ea10e41b240d181a200fa077c1c90b6e1e2202fc22103a500fe02080070876076401f81ab00a23f6402f900707ba03fc80584311de20fdc07740ff807e3f6402f9007000e10ec02083dd03b206ac02883f501df0744669405f808200fc7ec803b000e10ec0ec81ab0e261c440b8859f01de402c2c783f506ca201c43a805f03e24cf480785c50b020f6c510405f807e3f6400380ef20160fd4020803b0356163c1b288030b3e0d3402887130e2205c486793b1003e1604105827b2025010601f805f007e3acc003843b03b2010434d8ec681df001c21d81d90d3501060208357000e06ac02887130e2205c47618ecb1d5e173c2c085a91d9e107c077937f10ce47a49118ebe81df3b0c2db85b31d564dd47694041800e3abc1fa8ec30b0a18cc1ab843b03b206ac02882e905be0b94272843d235a35dc74b804901fe06a2003c03f000e0104761805f9b2e3aca020c007022a010401f81ab00a203bc7ec9007069a163c2cf805f1e92404c22a8803041613dc80e420b8b5e17142e385cb201e405c7da86010c9e05ac42e40ef800e082c6cb926b20ba3f9402f80ef20c23f0402b92e724ba1f32105cd97038a03bc7e04007807e001c1058fd924d63fb2105c5db007e06ac105805f2026135c272900307be1932105c007022a49ac121908c8133072402b8098800f045417585b1008216140d58171000e3abc0e885e310ca21ac324920d04163ec42eb806b0fa647dc2d4848f1fe23f8496086ee8417088408540ef80a2137c27285d70f91001e08a82eb0b6201042c2860f035601448d680ef1d2e3ac4767800723d2219c9b785df04161b7436f839f1da5001e1a685b10356014475f847525be001c0008ed311364dd475540ef835616148d686330c1e0144386870f007607449b7886710d221b48f487df25961d9423880ef072111c60d5805105d20b5c10a84eb1e121154770443d8436088465d8eaa87232c0c582861315f218e412240ef85d20b7c07791bf00e608d40298cbb1e350bae01f81ab1fb20bac9b7886d25963acc6b98f6e85d700fc0e88eb2808300fc0688fd920163acc02884311de20104175900703561c4c38781d107224dbc807869b1d520fc47da8765087349dc8df439183565002175c5a503561c4c38881710c2e3acc1758fb50b96489c9f3858085d71c4c38781c500ae46fc3c0864925ce271c80740d183560144389871102e20d5c6cb80d11fca416421885a51dfa1f4c2c080411f8216bc2e7905d04423b0c0e9c1c500ae4f12068c7130e1e03440e94131a5be475c09841d382e2074c10587d30b4a10f2105c1c70989074e0e9803f035605c47f48fed0b4a1f4c93c8fb10f32225c02b8eae83a70d5c0d580510e2613a417584df09ae05c40e9921726de10c42d28f050fa6196c0208fc9211221bc060908483a7219c8f485890356074c2d2869b04160fc401d836483a741044008f58822b1c4c38681d9022a00fc7ff8d97204a017c817805d1fba16240d5805103a63ee4246827f051e3dcc819864f0b66177c432888b0d6a125c81041d3807e3ffc02f902f1fba074c6cb902500ba06ac3878f4d08aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3521a5c0f3087614041a588510a820d8628d838f14ad0d2e1f8850106aa1eb48c88c61033a1ffc69380450cc6164c3078e9906d2201c0a781610f2225244ff91f51f8d0aae0b6816f0ed9026e52e843b00a210f425f854310a21eb463091910ffe11cc081884f19620e9428081270e0a146c41683e707d20aac22c843b0a8621448c88d270c1e1eb40ce8c61007a14040a7816103fe02341a5809b0f1a0f649da893b11720d844e243d9869624dc45b897d06c31d8c0668fb6855726dc21d8051087a12fc2a1884f231a0e949228459029e2552028c051087a00b6517802d06ae0d5422783da805b0aac1b0802c8723407c2a7905086cf4a0482a436199620ac446642ab86c229ba016c57d0e2a0d842b58693005a10c415583670cce23fa1b3d1730a9e45921b0c36706c10e3e1aa835b23f10d86028843c82ab0d5c1ad897e80a310c4280815506c20144016835510a21eb48c88391033a1ffc693808d0cc6183c1c5ce9914dd0d86016836110a20d963d69191033a0fec6934361886214040aac5410a2e146428d835706b60d9202cc35706b625344bf895a80a310c4280805900a2150428b80d480b300b41aa88510722016206ac35706b6150428c851d148a25fc52a402d805a10c413d850106aa0d8406a83f710a2055421e40d581aa29ba0aac1550a8103ee2848eac81ab0d8406a802d086209ec5178501024e1c1465880fb089623c40aa8541109e21443d6919118c21ffc2398479020620b436e8355228a0e2c15889c887170d5c1aa91330af215cc214842b2282438432186470e5e08b487a9143224216fc86b40fb88da0d84016843104f61404099871506aa145407d81550a8221443d6919118c21ffc23c8fe11fbe46aa1b0c4310a02049c382835906aa134428b80fb0a82213c42887ad232231840ce87ff1a4e0234307841d06c211cc23c882d07e628fc2bc857306ae0d548a291330852450439a864286c30d5428b84310a0203ec2a0885107ee29ba07dc43104f610f206ac43104f615e42b9856b0afa22742188355227a00b428080fb01aa0d8426881551dd215020aac35706b6146428d851d14b225fc53140fb886228bc280835706aa0d6c1fb83d910a21bcc2a085170a32146c2558a5881ab0d5c218835522623f6c7ee827b0a0204cc09387150e0a0d2c28a91ab0a2e150442788510f5a4644630819d0ffe349c01e858d01aa024430883f3105a03ec328815508e6156c2308a571176158c1c5877082ab124489c40d58ffe31842188355148211e489c405987ee2902016c43104f60d54016913d0e2a0d243b0402d886209ec21e8a2f0a021c540168059071e023406a844b0ec2293404b899714ba0c1428d91b50a8226dc427918d248a05544aa438f886209ec21e850106ae0d6c0ce87ad10a2150428b85190a360d962568a5880a3150428b8051149d0356218827b087a0c04280835511fe238428d854110a246443ff91770cc6122447340598862140438a85790ad6183c69386270eae229c205870f0fea150428b851f0a3646ac096894480a30d5c1ad930d095a2912016c43104f610f4180850106aa3fdc7fd802d2356145c2a088510f5a46441b28c61033a349c01e805111fe45dc473405186aa0d5c89b85790ae615ac07890b321c648a47c9914d228e01442fa914f228a06f431d402d86aa0d5c89b843104f610f4517850102661c542bc85730ad600b422580f301e2189c28a90d32166438c8a5803500b201f49148f93229a451c32385f504360fdc0de885100e615043c0851f0a361e5406a402d95420d548a2843104f610f42808133003e00b425e845507ee142442880bb0a82434c28d835506ae44dc8598059006a4f0c1c7445586aa451426084d128b6107a13dc4550a9e152c13d445586aa44f47ee8fdb087110c62188a2e887b15e42b9856b0afa227221cc5490a9a46aa218c43b08470d541ab83da88432a0425b8a6e883f299425e8a728813297421f8a4c87ef46443cb43dd8a6612b21e3c3f707ea25b21c8c7ad2322318423e87fe86cf0d541ad937a86cb0d541ad91910ffe198c245436186b20d54a2584170c1e0bae046896c855711d423b895e84f70d547fb8ffb0a8e46aa125c35706aa0f241db9130841711f41b4403b8796162401d836524ee082a10ec5650ade18aa106c6f70be5082e02983cb00e5076602c8039114507162318cf1275106ae37685a10e364aaa0cfc2131a51060e0c18c288317110c2208e428307177464e416b8b16073430a40518e72190a020c04706cd00fe2e98870800f05ac020803f204201440038ec5081e135c272827b205e121c7a6941508f21dbc16b870d1cd20aac14e8ceb1cd6301c7068dd5047e0c0476a8f431b0905ae020803f2042001c91680511d8a09ec81786e50dc240cc2e39024822b09ec76240d1892a3e1201fc051000e3b1413d8051000e103c26b84e5090e50542048407007d017e18091af1a4d010600380d1022a01044398007245a16bc0d590071e9217142e58037201e017c7da4041822a014400385ab1d8a09ec068843b245a16bc1aa81710082404c7a4858703a2062c43692cb0c163dba020c171000e16ac3e9811503a2060c003922d00a23b1408a81d104f60344020843b0b5e06ac02b816b00e64b2c43692c4822b01440038ec504f6034420781f1245a) (ReplayFast.packedGroup 6 0x7c54b844d08e20d5c1aa80d5109e0d6401684f506c100b600f8a97074e13bc537802d06aa0d6c7cb8586874f0d6406a884f003e2a5c226847106ae0d541b0c44f0a810d6602c83590872244a1acc0d5109e1eac02c853d003e2a5c226847109ea0bcc02881370a8228e4046843b11b213ac1ec835881ab007c54b853d074e014427a8357155a22ac836869f231a16248c084b1089a11c42cf80d50aaa0d821d3c3570a7a007c54b8aad115641b434f918d0b124604258802d0b3e0e9c494459f803e11241ab875d1516125c24f9158874f0d5c29e801f152e2ab4455906d0d3e12c422683a68863007c54b8157086116560ab891e8b1311344aa458781aa24c22bec77d0af30bcc76a45738d46508a2b5c7f72909158e3af884c8ab713d41238555a47e151a056c43b015a13aa2a4c8ab0a91153e7db822320e11536297873a8a970d5c2a4c1c52845151e1798f1c8a7b11245074537865a4732291c0ab041d145e3a492388a2b26b40e081cf22550f062b5857d06aa0f0220fc41f098212dc54244559e5e47921acc35906aa105c22a8418875b0eb48aa45118b1e46b227cc7750e3113de003903088f70ba423d44818902279455986af150913ae2758a3f0886288a275c43f08822882262d11b038e441224ec589008e07349de40ad86b20d54056449181da003222ac5790ad6115431540f781ee1f048d2448193ca1a943538a8e88f7001c1084475a8865102239c2fd03fe04da238c51d0a3e256a237c00705d20b5c10844558a1e18a2056c511015905560aa844d829e23e20aac155150200b455380d514de12dc21c892909ea146402c8a2f06ae0d544aa844d0a7a113e21d83da889b0554540884f231a1de415289ea8893058447c443da2f23b7a21cc15711f110c627a84ef12350ee61dc90aa88571d140cb4429903e2152210c43f0a81107619e943a881713d4278891488133b7c4198480815b02b420b43a78a6e0e9a1fdd19b29090fa618f83e887ef0d541ad8f9687e70c4c09c43e985de3c6478e4289849a1a9c14443d986b20d5431280af23c106962e081a48783122434a83bb86aa0d6c1d7c50b09090e9e386812b0a2646aa1c8c7d702690e3e411854287170c7c80441c58d3e12c2016c02d141e01440ac8928805b071417a8051005a3b54152890e86d321448c884b4838b00b417a9485029a2552016c2b1003e0d541ad87f92322071401689d11f2e12d4534402d838a1ff43fa87f923220ac4016835b09e6269c33192b306c2146453284b513990d86210853e838b0144494413d82ae24a2016c05106ae4d2c016890f02ae234a016c15505ea01441aa835b027a00b44998f9714f63b543fc9191096a0ac44ed413d80a2007c491815711e100b628e84f306320bd41ab835906aa0d6c76a86570fee1ff430788ab0fea508c2a0869f087612ac26884150811009e0138a7709820ac4557402786aa009c55786890911009e1ab8355097a0714545401f82c601640168361003e00b4013870d027900b602c8423145d009e02c8aa7005a056c494401f804e007c94b800c86cf28e4028891286c3112422688d886970cb493140d391061e6c069427b8dda030a125d1390756457a106cfb3114d01661aa835700b208341d2856b0ae617cc37f87ce841b411c1db83cd078644d207dc53109d90356341836080b30e942b9835706aa01641a5904d04f6431202cc0d50af215cc2b5857d041a016425d889c80b30d5c85b820d04960e2402c80fb14ad01661d2805901aa11421b0c35506b63e02125d0c9049611f4850420d95020d842b9834b06ae016421d90c9216e3ae475e824b01aa15e41ad820d0956145c2988643218e2a5c537846f08f629742149393247908361a5835506ae413486283a50ad615cc10643618ad615cc1d2834b06aa0d5c82690c50be60d6c24184d115021bdc255434b8ad615cc1d2835704960ea41e090b90be60ae42fb427ba7d21f3a125c355215a0e941ab856b0ae642a41da90af0be61bdc858849309622a020aac53102a904f61ac835b04f501661ab835500b242b485b83a7217d01661ab835504960d5c1aa9139075a4542028c05100b2035606a835706aa0d841a5813d0876153c1c883a920310d8606a835706aa390421d854f06ce0ea480e434b86ae0d641aa835b0872469c13dc54b0a8e13b206ac35706b20d541ad827b0876469c2a685491c8204f4276405980a201641a580d506ae0d541b0434b869601441b483a7077e0d5c85b436986960164028835722a20eb485f4365878a2fd21a5c35500b244e41ab8355226601441d9834a86c30d8485483af21550d861dd83a921690d2e1aa90ac84970efc1d9913281ab0f0c125405980b210f204dd0830745016602c8f1500a1016602883a508a2035402c88512322349c307809b01e6014438a835906aa107428484d114ae0d2c1d285730ad60d5c1aa835b2266413489f83890be61bdc2558a6486970e941ab83550986424c3e78a7302aa05843ae40598876014428085430a82130c25d85170a3e14740a7805912b10356079809b0876014428087150af215ac1a581f10c520d94428854106c203521b2c56b0e2a15e40f8862906aa46441b287ff0cc60e2c526434b813601441d2834b08a103561d285730ad60d5c2a1854107820f0c1d485172172427c85d85f307f6)) (q (ReplayFast.packedGroup 6 0x13a420a80610086001c020858f00f616b40688169030201dc81784f7008e073442c921100ba34c20c0c16907ea0ef47164169800e0ba416b82111f3640940fe83f51a6d034600f84d709d2105400382e905ae084438987110b5e16040688f9b204a07f41fa898281a305cc2db924f1f720fd450f407b8086018402084d709d2105400382e905ae084437d80d100f616cc2db924f01ee0fd469181fd1f4e0e7c7c440f7a0660e7c7dc40d1800e0ba416b821100c23e6c81281fd07ea38cc691407ba49e163c003807b00ee0fd406881d11d4d034600393bd008a3cf203dc58f008e07f4a374041800e1c348148f9f20b2011c2cb81cd077a034437d807b2576219c8f492110082060423682630c6101ee2d985b700f60e7c7e240d1803e416400387130e2216b483980d10b5e16dc2c081731f8903460038f9f008e04c48204079a5ba3f62032c1ff1dcd0186021870d0e1e1bfc1a487588087018480e804320d601e482a8f63000e3eb40688ffb0b2e0ea42af880324be3b640038fad03820a4c7ea80652139034600f8061203a010c8358079037a167497e909d000e3eb4389871109be139482a84ab0926034451485810b9606fc7ea407980f20346030901d20aa0edc76c4079808641ac030901d0e1e034424781c301ee3f540eb807919be4a1466e40f7803e018480e804320d603440e187130e221c3c0b4908d0b8a03dc2c081a31475070e37b909d092641520d1c48f0e221c3c3689285146103de2e280071f5a1c4c2ce85991ff603dc84041698c66066417482df046249ba068c0611c6a137c27284ac80cb1bdc1cf404380c240741a780071f5a05a426f870f09ca162c82a83b500ca4234021909d0956124c3718e391c6e034466c838d054618d45778dca81a3001c0e68fac8087001c7d68043039e3b62021c061203a41541da870f00860e7c7ea81a30daa09fc06892728347018480e9055076a16d4247826b236d010e1da85b5000e3eb42c586dd0de2179484b88672422010c7b1406580c2407482a83b50b6a001c7d6871109be1c3c27280651faa17440d188ad051e1bc436d8ed9212e123c0e7909925d21f2a0d1c01f0e221c4c030901d20aa01947ea927f0ba205cc1da85db09be139484e84ab09261b8c71b87011d76169c7188ffb08ee3d8a032c3b5000e3eb42c581c300ca068c84e8d0525d24bca0d1c065000e3eb40e183b50b6a162c2e692890dba47f40d1886504fe497c15e426b800e3eb440b886d24ad01860038fad00c209ac83581c306ad09ae0308f63037a001c7d682d709ae0b9427285c92592425c13e826b052a3fec245847d1b690a5600f8f63000e3eb484b826b05ca0b5c13e87130e22135c272859d0b02415424384791395018682a8061213a137c16f82e509ca0d547fd8f85095e125c1d08fd5052a0a0c6e583c31db10d5603083550bae172484e906b1faa3e1424b8283253a3d8a1aac061213a001c7d684df09ca0d54835858b06b6341443286491f0a12bc96983a11fa90d6e1aa906b079a3b621aac7130e221674290920a80c31c4438785d31f0a0d6c83586f7073e0d543688fd5091e01841b38381054217e21c0c27f20aa001c7d68ffb0b2e43347b1436786b641ac82a85d3251a1c4c38885211db216741e18ffa86b73b647c29055000e3eb401c81cf00aa0f3403a87810c920d6c36e839f19f63f5413f8f2086b741547c280071f5a00e41e681cf00aa01d4965886d0b1647f41abd2dd1fa90d56388870f177d0af62e687110e1e470c36d848f07260ed437b906a82ab04e424284870096169c2028380827b007c10a8211010647fa06ac3311b0102b6026840f276a4e8202cc1cd03f624d2028c01f0b4a4aa2013c51f0a82216c3be82f72909007e226895511f214f418e801f112a04f200fc01f152e147c01387fd0fea14fc27a813c805b0af41a04027803e2a5c016815500b2107c01383f70159009e00f8a97005a055402c841f00a2007c54b802d02aa0f041dd8026815b007c54b802d02aa247c25e892c80b300b41ab835b0a6212b2016c01f152e00b406a835500b228d426080ad144d0d561d383d8815b02b406a83551f3201641dd836687b302b429e8aad063e007c54b8355201213d447c84311f3224a21d3c69f015a0d5c25843618152462c922435985de4442056c0d5089a02b402c8942815b035429e8aad063e007c54b844d08e20d64a118603116222cc41b87f506c20e9c80482290a8623e42648cd1084a02b448b43a781aa00b400f8a97097612f451a4361955a007c54b853d01aa00b418f8a2b150a130c804836111d90d661ac8a8086c3007c54b84f50b290d6601680d5003e2a5c29e8aad0d4628d425d88ff06b23edc27a815712590d660168aad0d46120400f8a9701aa28d425d853d063e0d6422080cf0a8626ec427885b12ea1df44cd82f106810d660168aad14be1a8c52c40d581aa0d649f3842286b3007c54b835506b639ec7cb840a81ab007c54b853d155a113423884230876150442788ab0a9614f400f8a97155a113423884230876150442788ab20da216c3be918d005a0d541ad80d523020d6420f84971f2e151c48f43598a7a2ab418f844d003e2a5c238842308761504427918d115641b406a81452302417c224802d0ebe0d5c8ac8433195d03560168aad089a2564351894c805b) (q (ReplayFast.packedGroup 6 0x121c2318a7d131e147c27a834107061ff452187f50ed214fc2618a2883fb056c0b188cb11a2230445f824d05123b04474915d11c502e60fe815b02c602e20fec3cb03fa0d040ab87f9119623bc480919128690efe18e8319127907f61e583410ff246440fe8979120e46c44ce41fd86821ff43fa87f90f5a07f454d892f13aa13d47ca83831dbe2a1c52889ab14e907f61a087f9232207f44859435124107f61a087f90f5a1404239805e817300740b8802b118e234405c88bf12020efc18c81fd00bd0fce279853e879b0ae40068a1111aa053c1e6893e87b351e49d443cd82e600740b882a1055a055c4ef81db1382244412682891d82280c4fd846309124d8c24393f321790f0e0b9817506720f0a1e5c2ef05e225e21e3c51d0e590d1e29886d286871ba444c877d1daa521449e42219a5e151a006c34300190196111822121bd0036006899502c205642b6870d0af6007401580b90c5201920fec1ff03fa4342006c34702ea05dc176816100190f0e06d822e801b0074012802b025602e400643c182ea05dc1829057207e0bb21dfc8fb120219a446543bb8c4a0c4482b43b799663b6a1dac68323250ece2988f568763027491043a98d96090a1d3c68f23250e862e49370873f2d941cec44116f908d69018b1280f708d403d822e81772e4c21f8b7c8043008400b80ba872704743538323232d0e4625c8cbe871b33f40a141d383a61eaa1c0c1ed22010d9e0ab8b4886b7144c1f94357a31e49121aac0570e7d0b7e28c81a285af1b2c3638052857b460c2a342af89ea091a14ac6250f090a4e28e84ef0eea12d2028c1e523f608bc8da8051041d034e069863c84d70bcc1c8854684a746447814245a31a4602121c5310e7507ee2898857081a070c20041d98d0645720ebd19123461c5a0eac747061a1c820e9d18d2489073e29785070e7e015c3a041c789f6042420441c386223da43c391eb0c36014a02bc5cd23d6181402b41c18d82094a0dfc069073906a630285cf00a5068e277853e833f31840ea819c8323012c3f783850b4e1c9200fc01f130d061600f88048303007c806416b803e223a0b4c01f1f1d057e00f8f4e8263007c7b0411f803e1c8a08bc01f0fa9042e00f868681ef007c46240ef803e2212068c01f10ed030600f88d6813b007c3644099803e06a203fc01f032101ee00f92a880f3007ca244073803e0272035c01f27f1018600f84b280bb007c9484059803e490a02bc01f2469014e00f85808063007c01840478a621afc39d404389e6147427c40418efa3b5201dc4df0e1e139467d80988003010c121800080731404847400180760104030800700a6011c03d800100ee3e6c75383cb1a510006003870f00ae39bc0e6858b1a5a32b40ed805910ce2194908925f10b2000401c8eb71d660ec496782af1d9501660e680591ffe16d492b4059839a05ac2f392570dba1a841cf901680af409482c8ec3200e16440e583b303b1011e02087130e1a011c003805700ba01647cf90590be2402a02cc05d000e07f47cd8f91079607442c294010c29014e01d80610086001c03d805300ba01647cd81fd20b101760038ea703fa3b1a02cc04300c200ec03d805300ae0f2c0e8800725ba047a02bc4f72051014e1c3800700a6016403b8eb7039a162c01c88590f824844324886700ae3ee40b987d30b4e40bc02e85e10b6601e202cc053000e01040358ea7039a016465a406b800e0f2c0e88cad00b34b740ed405380b201ec00387130e1e3e6c81290591d8616440e5803924b61f143e388750fbe4b2c122821b00a60fc499e922f20b9014e025804100a63cb407692a480a7001c7cd80390396014c03983c92079016603d804109d2135c20d806500b2409482c87e31df9016603d805900ca001c0cf83cb03090196003806b00ca3e7a035c1fd03f63c0202cc387000e01dc8148eb71dea16440e6908b00b21f04908821b0c92219c02b8fb902e601ac2eb8cbb24021f4c15185a701ee40bc2d9929a80af015c223407b80821c4c38680478b4618a201ac03503a5010600382e905ae083c8f9847a80770184003803b1f3640947f28597008207c476183bf0396308c0ec8057200e4b747e0404180c200ec7f290251c66018401d8fe5008e0102027c6fb0d29011e81e871309ae1c3427286291d1e516432590608077010402180070e261c3401d80771fba011c0e6804f205a16c403d924f093a0fc431785a1205e04c4810407b800e01dc0e68fdd008e07c442c921110ce493c9b7404f9fba001c03b87130e1a1c3c75b83c5009e07c43168f251d1e0fc410d902f0aa6200c8f4864910ce042c0608079a0661bd407b404f878a001c03b80470e261c3408b885907e21f1c313880b0b4240bc25290208077010400382e909d20b5c26b870d0076105c027403b80c2010403c83bd0e261c3c03d803b0b7a001c75381cd008e1c4c38685b126de127443383f1242201fc0f8862f0b423b3c0988ebe807701e40e880d1077a2d9407683bd0e1a38f402180070e1e3c5c01d8349078e1d740af8bf881a3018403d83bd0e261c3c2f88b651d524b74717900f084e03b4791407b877a001c0ed807b1f12073466d407b877a071c66d4079800e3e342c58eaf079600e407785f100f23ec2020c06100823f9492780071f1a3fa40fe82e905ae0844694404189ae) (ReplayFast.packedGroup 6 0x183c3b9456d82c623da2afd18d0ad51556267877d2909154e17a81f289470d4c1a7811d094620ec3df8778840b1a9c191811d0409152e3fc853c8943128441c90e88a7b0bd4a424537866e00ba291c5332751080e10182728a43146c070451781ee052a28acb75087e2e02200ce9d0d1e21fa0d3c1a708010dbe8c688ab06dd131e1a883530fe1128626484c70d46128227cc5090ffe229c5d185e88907142434191950906341c27bc4650c3200c2203c4071fd513ae18f8fe689d30b648dc44e18676473206dc0db046513163a5854c8863171c37985f280a316843038030801b00340284073801a01ca0e7c00d039d087e006821e876f00341db43bb801a0eea1d8c00d076106a600681a885af003416b4057801a015a0e1c00d038507ee00681fa805f0034017413d801a04f201fc00d007d007e006801e830300340c04169801a05a20afc00d02bd04c60068130823f003408f4117801a045a085c00d021503de00680f6813b003404e40b9801a10c203fc00d00fd01e6006807880d700340354061801a018202cc00d10e1014e006805880630034029401d806200360068a0b0172090400e40b992de131405c44df89e6130c28d84412646211a26bc6bf0fb1003600684c583e2007223ac2dd09c21d021e2d44108ea45ac1e290c28967145426244a589e64c8c25a449da2da43a2249c339029106260c487088903143c392447d81f2016c3b1447b80b601f43b54479825614c423193191f3106be189906280e704bc03982e682230c7c28e811080a30ccc0f2822f035e1c34188805100e604bc77c405186221c3419981e505ce097402844778a621afc3a2833b0e7d11c62988f4a889f0bbc7b6439186460e421dec51d0ae5082e0968b0a808b01141054365877a0d921dac50b0769113628790f081830b6c060444986ce2f7a0e0c74b0381111e30e87d084db0bf413644398e621b4a218c70d134904c6098819688130be4771425585b209521e1c5991f7509ce003827285d30c4465340c185d203021a2c34502ae2bfa1ddc53124560e0416b43b78a620b5c39f43558882150a1a2c4f51775087e29881cf860e0cc43a483550a2d05de34182c882eb1d14005417189e605c4581417386621d34a1d417189e613d40ab8bbc81c31e8429f402f8e8e073a015c3110c4a1eea00ec9950af615d40b9817502ee05c4015801d060a415c107860f00060edc01781490c8a0d141dd806501da0382032c06521ce087c89743bb82c22322017c159005d0ede0ba81770e1e0cc4176402f954605d40b88305041e023482b860f12da249200ec02b132a05d40b8802f20ae084c8c38311061e282c4e9808d124a10241db831b077602bc00e43bb924a00e448043b7924a05c44de84390a0206744cf87b3054a22a442389b8805f00ac4ca817502e2282c1db82cf062e083c046802f077623d42238430876f183c001817502ee0524017c02f11e905263868f66805f05c40ba8447124a26cc11f83b6805700ac505899502e614dc0a4870f1e6100ae1e18994804b0cec176401d803a0094017802b211e0f0427a8a46876f0bcc55183b712de0a844f4443985e60eda1e1c8f502ea05c422383c305e624921e1c3c312a205d40b9831d08720cec52d822f0a5203147e1443988722aa2223c30f0a4510e60b98401880252121b7c36f1ab910ce1268efe8863249452583c189fe423a0a4c32d07810386012802b02920382211c4fb083f0424135441b86020d0220ac4bb0451102e331915c8813058c47a44018fee463445583ca87b30bd43e18716879b13cc1dfc2f507f6211a1a3c4f303fa0d0e8ec8f94817323d40ab80b883fb13cc4d340b991ea003405c82b9133224ac1508a1105e227b418c814f02c6255c1fb8a9883e734941a040b9817215b42bf86dd03e60ab434a41f385420d1c0f981fd11ea02e42ba92bd079a0ab41a14391823a0e421a1c2f3077e05cc0b8816303b6176c1ec894f127a252c25e86a706850f661fa8a7d07b2279a1fac2f307ed0f66353811d051243ec25e89ce879b2414486891d055a0a2448543478dba0d1c05c43cb9aba1b5ca1843478aea15b40b980250afe05c415082ad0d32142c231848528f215d42bf93a9068e12c20f9c1fd0dba23d405c800d0aea15b40b980250afe05c44bd8911127e049c17e82a1055a058c4ef89c10d32076c50382890a16147c5018463090a0f2c0f9853107b107ce4ef86dd0aea15fc0b88a190da61a943f981f3223d0f2e36e85750ada17cc2ba81730afe05c4a3b875f0e6212c20fec14f11e902e605c81fd029e054c47741fd855a07f41e680b90542053c0a688c7117e441c46588d1063209342bc83831d821ff446d88e30fea4d8c7ca846311d107f605c82b9029e23ea05cc3cd05720a8415683cb077e02e447d895702c6055c54c83f7125502e61df80b903fa0fd40ab88f487eb0efc1e5800d02ce10044858939139e26fc28f8341071a1ff408e87f507ea10144e54401877e1004486893d13ce13d41a087f90ffa1eb43fa8edf1f2a0fd44f04401849a1004482894f1d8213d44a383410a16121c3fe84630fea3e544a54401849a0a242008921123a147c1a087fd0fea101448c850b2325101626081a288033b041fa8a6707ef147c27a8341211e1fdc3fe808d231a1fd40a28541018a10ec07a43f58a16)))) (q (q (ReplayFast.packedGroup 6 0x3b5205cc5010f56227c02bc4731a4d004e004866900b646c44af88a701f204143bd8123033a4c2c3d2400f8ba6177a004c5eb12a6162416284f50012004c2c84009858a147c2c484f5024e0d4c1a8800f00121c1418084cf1056131c3d988a710a21ffc8898a6c801f003c009c70500130024552400f80120b1428f858909ea049c1a983511056229c00786630ffe2a92007c5890012003c17982f90602285415489d6801f12242c4812706a20d4c16284f50a3e20ac4538009001e183c693801314a60dac9b18a3708c612ec54440138b12049c1a88353058a13d428f882b114e183c69384c710a20024009400f8b120b1427a851f06a20d4c09384cf0f6604dc0469077098e21442a0843b1056229c004921b001e349c529801388422982007c589058a13d428f835106a6049c26787b3026e131c428854107f2003c4fa816111b9003e2c4812706a20d4c16284f50a3e1552004c0130012118c285800f02e614c40e4945904021c8433d805704860ea405c405780ae06a425542018a620b3c16a874128a60eda0e4c53108c6142c386871d23d61a2c16782d5076e51443a0400f8392004c004800f058a162418e83f711ed07ee18e87a08393004c004850b02e6087c50640c1818208e20b9c5f11555003e28585f10b120bcc17c800f0e920e9c4ec400f8a160e9c4e140098b120b1427a80090392003c16082f302e507260048589058a13d4163831d02e705cc2c8400f8012003c0b98cc1058a002400781c9153e130453641c98be216243a282b114f23b7c4ec41738be20b142c785bd0e9211fa007c009001e0b1428f858909ea0afc506400f8be21d240b0890280130b142c484f50012414c2c84009858a147c2c484f5024e00241a88353099e1df4007907d1419003e0b0817280130b1428f858909ea0d341a782c11ff2406c0048541206e21441e887ad080e104409b907f1f5608040078311032e1c7c2d3837c801f0b144c684bf130100261a7901b069a3fe400982c5001e00242ae855902e605841e485bd08fe491c0e48a71097e07ec51941c9869e406c1a68ff905960b1c1628589001e00242ae85590986130451289e307a615e476b90690fee1b8c96687e903920a1a23fc5f1058a17a455843c9869e406c1a68ff90be20b1400780090aba156436e83c914f212fc51e81fb87a63b5c0fd906887931b7424785f10ac2003c004855d0d7e426c35888930f163b5c1e4807082e7004c09d8589026615b40b3847f02e6179a23fc5f11205004e162801308fe128c16285ad058e16ac09d8589026615b419f83f702cd16b62d582c50a3e162427a812706a60d44267877d290a0b14009847f094516ae00982c508fe162417984a38b5605842d6447f88fe178454f447f858a147c2f8858909ea049c1a983511ee211fc267877d094641f450d44a38d06142c3a281751e160b3c24484870b46136c39f87410c0a01fa23fc0130bc20b1453f84bb0be22aac341846d0e2a158400780090ab21d1484a866f11121e2c0388ed68027178416285f10b1213d42c8860b002611b42c482c509ea164428f853f109e20d42f087150be215841a9855d0ab20d3c2518cd10d662234443866f08fe2ac42fb82bf142511fe34190488027162416284f50b220b0428f853f10a21eb409a8831109e20d42f087150be215841a9855d069e18442518cd10d6622343cf888700263b7c53c85ff14e1004e2c482c509ea15841a6801300120d4c2ac810f0ce211fa308c5f10c172a3454185ff8e8a414a2f0c2c50b1217842ff8a0505e60c741fb88ea8bff178416284bd0b1213d42c882c705823e5442d877d068228322f0c2c50a3e17c42c484f50bc212f425185910bee0a7c4f845f78e92414a2f8c35306a20b142c4944f115e17dc3db94310a3a13d442885411aba109c2f8816111bd17de2f8815102c2230a2f8c5eb0be20b141a983510b12513c18f87f9112917c6162851d0b1213d41a98351289e21442a087b7115e2504a188d5d084e27e22f5c14f11ed17a62608a788bcf0b1447284c111f91796183815e8bc7142c029871c8bc3058447545dfa3ee01a40bf45d98d861ae4018409d8a161c8438e82d10c3e186404e83b1252a045a2ebc2f3023a14941c6447588d2198205cc70f0e8211d416780b909da181c8f545cb849a3b022e1c3110d960b5c03c8621031e1c2a2e0c6210e4916be0298d3c8b431b8438b4085810a0072124c44b1dc907ee2d78070808f1d1402388570b9e0c4c3a28047023e18140fd40b3862609242d0835a8147028c059801c8b7f1cbc02b45bd942613044fe45b78b3616640d7441786d6112c8ca841688531084214884a8b6b13c42d9c8b30fea10822d8c66907b116be96590f28b5b23ac25b88e48b57281425b89fc8b431fbc0d7459f8e1a11e41ad45978a260e9a2cac761035916461a983510252147c9ca458f8ea61d1450d458b867a492a2c4c92702ae23da162c56d15290afe1a983510a7e0b1442782c1057e20b21a1c4f30686211a162c35306a2038416282c72729073e28581ce83230c4c289819106b5161ea1884271ab9102e8c8840b0ffd161629692da8b031a3c8d94497892e0ad22bfc5d3256d00be16e82d5005d15ee19d802e8aeb0dcca2644f98d9e3dea0e3c66b038d0bae1b584f90cc61dcc8ca860f05d649222b9c6630e32) (q (ReplayFast.packedGroup 6 0x19e3b7806716b202c429c81770ac2053433d85971efa0c7c28e80a10176087c836872d0d3e18cc26e84b1072a014c23d860c843f147445a85b50efa0d8a05dc51d16622db45708f2b05de1ff42af8e8b0fea3574213854081631dbc81d851d0a722dc405d8b5901620ac410f40bb8176150210fc227166d06ce5be8239164d02c6033876f20762d6429c856103662d8c18b814d016210a42b2840d0ad2130410f8b7e8ad32de41b08b248acb15945a584c1168d159628e856516fe2ce411384208acb1474260912d0b662de2214cb7309822dba18bc5130cfa17dc00b810d072e159414d86d283671dbc81d8b5900ce14e4123885b0efa06cc18b8203081a179c81d824710b61df442788ab01520d8e7958b32862f0e2c12386a51672089e177910e836705345ac876f20760e2c123884f044e0a6c0338adb168a06cc1b08b1c844f1a945cb421f86c22ca2101cf2b165507f618f912281032e2c5ba8b6906be12fc04041e395be12fc5724081888644e2033c0670ede3ff418780810a1a34d47cc814d059204e41ae90870cc602340fe821f134e080c45381e316ed087e7fe8b7508522e02101c31f05ea46bc4d341fd9ffa2d745968b5316aa0bec10f871683c71fd42108b82810302045af8ba105ea1dbc0a6908715da3ff45af831d16ee2e0c3d084208103019c3b78ffd03e2053418b8363063e02045ba8b3b05de0d0428e87fd0fea080a040c2a506c63ff42b4855905ea0c7c28e858f130a1aac35681fd099a0d04745858d0fee18048c681a91aba05b4113808103c5163e5a18b4716562d1410f84b48ab32b9456d855915b115a6836858f11690d8e28e8ffd16a6045445387f508422d5218bc2b100cd080e2108b80838b043425985f6822b2d5c5ae84b5165901b628d8b8280cf1dbc033831700d902861018f9880db019c29c875b0ede3ff45b1814d210e14fc428885b23221df405083d500da045414d927b0c6245ca036cb5b0a7a2e72033c067061e07142868f990592169c09c806d051a1964086943301a101b628682c90bee19fc1cb810d06c601b20e2c76f1ffa053484381c5016217fc2b4860b8c162e745b98b7f043e17c2305c4c116ae2e2c1e68b348bff2e7c2608b8c8ad305340e280b10bfe0e5c2fb84d309a20f5c3fb884f0ad117fe0e2814d0bfe1a7c08691170bed17fe05882b5116622d43fa877d0ad315a45cb84c109d62d5a0e2c76f029a421c29c875b1ffa14fc42788511156464405083d5056a1a7c08684b30bee18c40e245f7861e095c2c444b389a64eda1eacb5f17422e7c0d08b8c822b511c59f84eb1699019e187806700d20454286814d1f410456062876f1ffa0f540a68115016212cc6ae87b7231a46443fb884f0ad217c4260853d16ad17c659c84b517110f560338069018a1dbc7fe830f04ae03440a68139022a134c26880b109660f5430145df96ae13045ad45699716479c5ce44b396be2ddc5c1843f1f8d07162f8917280cf03143b78ffd00ce071418bcf991efa080ea0482c8838b2d8c0a68115a10e14fc4278851231a46440508fb71aba2d7a050cae515ba2ba40d08aea80cf031403380a11f320b2414684b081431dbc81d814d014202c40e2860316be2e845cf83cd167902c657284c115d1028684386310a721d6c8b9853f24f6213c5ad8549173d019e06285390eb61dbc18785f7014202c412b801d0962053403382ad0536080c7cc82c9022a19542e383e1096610ec57a81711f8e2b4a101d0870d3e02c4187812b207617f42b286d30ad209641c2827d07b6080c21d83170a82177c42745658aca171c1c283de8bef04e426984d1095917c693d8b9d16720a4c5c445eb86560e2c56e45e98c46187401845ad8b5a00722f3cf2b1635178627984ef1715177e8c688ab028a1cac57645d98d0a46ca1dccd850982363a1b2d0c106ca0ee489845178672145a2d5cf7b0b5648ea2ded453088d16b602e92f48b57188430d85d8805300a423590fe8797463445582b50d3e12c424683ca83670d6c05082570162007429c856103661d7c42b41b39156463430d807903660f2a2c8c2ef1da9163e3be84ea8b1304e4068c0a101a11036187812b03ca0ccc12e875f081a215c31086988ae7096c0a4456d863214822b0c75f08191576a238dc68ab319b41ec4555887645fc1cb83da899f146c21f9428808f1afc02384b0898f1304a48401b8a26006a255c78700fd128e2608d42843b01fc88a40d18162007200dc1c306760c4c095870d14921d14251840d10ae19d4340821d022e034434b826100360d6a251c3130e8a1034789811f0cea128a0e1c7450f0e070c7b484a3822e1af488a447f824611f695c801488f7188430d8030882334bc2bc404190b60bbc02044079c3640546e042918522197474643d385f204da1e8c02125250f263078988875321e494c437da48a380a165c51f0a3632020f1c1e305950976388825c86a70c2410a4009801211f21a8c00908f5067e004819e869f002477d4015801200521a6c0090ee10b5600487628597002442142c58c663a2a160c24d1f7d052e4b1814b1eb6098215fc5730e2d0a16766885085031edc3dc876d0fd60a12106c4c30419090e8bb91d9080908e621f863920bd015e42887ad2322015a10fd1d9084106a619587070252463445582810f4d05ce17a91492306) (ReplayFast.packedGroup 6 0x118c0148539025a14cc0d781f30e1a0c4428581c5026213b410c83e510b61df42c882030112121c1ee92b507de19ec2e981e905161b4a1f2c51b220e10845b841f3835e2cdc5be80a508c600a4883803707ca1074427885b23da1df42c88203018a3a4c1ee8387086e07cc5ba44378a360f9c21f8436883b146c2108b9903e70bbc7498b730cd20f640f98b43063e13e45bb43e5835e2cdc5be8037014a118c01491070d8a0f9442d877d0b22124a1f2c51b08423a4c5b841af80522b2a098c70d014a118c09685330a1613b41f28b7d0b1603141ee92b5070e04c40c88820814b00a45be851b166e02940d7841d10a21eb476f8b86883b146c204cb87045b10145cb41af85de441c5668ac9035e0d7c20280e110a2214c161831f063a0c6418d87e50eee2b4455a8abf157609bc37585350b161ca41168179039a176c0ed8ab686bf2b342608ac8814b00a429c8167014a0d8c0148b371596441c5c3810904d62e6a052c029014a2cda1acc53102624b6a10ccd3d0432065a19bc1170775083626080e080c70a942244037805214e4883806316a22cb45608b550882146c2a08851041a0d7c01b8166841b1eb476f8b5723220be41da8b5d08121c5c12986630a121224229921300ed04562208b6681a32dfc2618b6081630b543c64063873e00a429c88410052441c19b841d05e62cdc03180d115be2ba42a084c306b2214442d80e115da1eb43be83191dbe15842388ae480c72cdc0148337083a14e429981150622018c231850b0a464b6c1c285d30b160cd432a875f0e41018e0148b630a86214442d87ad0efa3b7c05880631e562e3208ad107041a146c2a0885110b604543be84630b220e14101c58b066a080c5a7420d96fe2e045b0820d236110768838abd156a2b345618ac705de130c28d80e106b20c645688063157d0cde0149107083a2cdc22d83b5066e146c2a0885110b61eb43be8edf0b2211aa19bcb6116f212fc19b445b883a441c29c845b0a361504428885b0efa059c2c887ad1dbe11ac23186c509270ecc2a38b4e88d70a945a3445b95c62e046588b7908c61b145a285910ffa1fd41d985410a3a2e0a20ed107157a2b1c28d854110b61df42c882a5157d0ffe8c790d8872f13cc27a8bf0816b13d42778be8808f02d4023438f9c2636a476f8bf28497138c80240638d9e103201bc459027604b4247916921ee1d7c3b0832f0b16103418883850d8e1b2c36784a709a611ec79f91510e4a258c03193e900b2092c01b43858a664ad42bf84ac86ff079424943638e8a10721afcb5b09862d4219bc38f1dbd0c5e2a0828390b61df429e41e3a31a1fdc29e41c5862216aa0dec31b21b104563d69191022a116c5678b8b1dbe2cea0d7cabd0cd62b3209ccac11dbe2cb2058cb57159215e45a340a5970e2b2c6588b9881430b3c9cf407586221a042e04037857643ac85f81bd01f200dc3b3807480cf1afc20640478b5a029400e402982560c3c033870f0a62053401484630a1a3df43b78f9909da02841ae813907ca02342568397246617dc1bf929328660b648fd80b1032203445738541008e213c8c6808083232df421f8b70808f1504428885b103a1df41ff948505de2cc2014c06700520a6c19b92470d9e14c43948047061e04ac29c8761062e064432381e504ba00c423d81891d6a06ba0c8c5cf0961034628f851b15c5020658f924516a900a60148067010203441b1846a81a314e403380290db2020428985f70322155422b804716c606441b1913905060d7a040c53900ce00a436c8457008e1d8404080d10bee005c1cb83e107b616741c240d1838a1b2c12b814d0a620c3c09584d309aa12b41cb80d103c60794a1c80ef031e085c2d1859907c5078e068830f01ce02dc3a082db01162bdc00e40b780de4c6c26e408183c600a602380670a7200a4040831708d61b1c36582d708f616dc0d780590b520f8c22b80b7042511ae298810d095e11ac068835a8103011c0a685e1010215643b7851f0c1502ce2a285408053011c033814d0a621c3c187812b0a722d8c1cf84590ab2150c28980b3062e214c3bb8569207600a42c4869f0d8e1b2c7c3847b004a06bc2c786630dcd1626023814d16c614e422c839f0a86216c3be82830ac1009638781e5004915a605b862508310a0e87b84b122ce0a0c96e91248ac32cfc5958adb0abf0c7486c45598bc2020428f853f0bc2214442d91910efa045418e845b21b22cea22dc5f124f6269a1bfc30f0b11078e36c804716c6116a040cadd0ab22baa023c2a50a720ac4023876f08ad011e03386bf0ac21dbc033859706fe40ec1cf80670d7e0534298830f0256011c25884af0abe020496e839908d211ac0f1826122ce45a487b91250ad20a0c448858c8b2f005c2af435f96862d1c1af8b4083c745fc2f081e30a3e1504428885b23221df429e81148b1b2d1459f8b1d0b1a2b6a2c7cb5b16fe2ba4594858d819e3eda2b4c70f0e6e258c929445b8a721d8422d917f22d1159628f87b48ac304342afc6bf0a620c3c25984af08d61622206c40d096113760f48214881b1f64872817e86c7144c36386cb08f6060442b81e90e6640d218bc61b085e06ba11cc0ef0131089e3048f5c843f33d42608cea82ef146c12140bb81763694713866d1c1d02ee9588da70cce367a033cb9b0ede019c058c4f116e1))) (q (ReplayFast.packedGroup 6 0x15860a78d4d1932025e04b831d078112e60ab8c12893b357c20b8c4288bf52141a0831b18850e6e22f84b9038d05be0b6816f0f4d0a1e33482fb0939075e4ba856a805b14ac18e86a50c06508c06288b1116a08cc3f5877d033200b414341c58602075a065cbb7019506fe0df839a81c74a846ad80e30389155679b8f2a81973a846ae82b501f2032c352847e88231a9420841bf837e15522acc1e5066615ca2aac5cf25ba08ca075c3e30b920f6a00bc01701d5067e07c819e8a930c242a2cecd0a9514ee334855289f31d2ca1e44c58d7e1312275c31906bd13960f5801c89c7344c1d18be486970d2c5f344dda60e3fca26ac23d1871134e285860f0e360ff41ae848a8397072c88c44cf887e300a0d0c43f0341132e58483a3158112fe80a86a31b8912ce1328ba683ef02e417a8985035207dc69344ab85ea0c7c89d84eb25b21fe445591910b4241b21c5c38b1da9004e8d8889f231a3a840098d5c894f142ca2c81c8894b01e413e44938a361474704448586664a0a1dbc0d701b2007211cc2cf1d99062619d8531287218fc1db873f0d8e190438681e5062200cc23d81891e7100ce188833b03ca258401984d900060b9c30780a7230e1c9404c818f0cfa045a019c33b03ca00cc9da9187014e063c11c427584ea2fca23ccf2f1da111be25f84a488d7130c29d407180e21952234c51b08b70bfc12144538c72110435d443d8a36208c1ee442988920e8c6884421888638fa20ec50b0ae9106e28d83dc882f0c8c2eb440d8a12105a200c30d08010f96387847887bb13c4210415589c605521e8c74509550b7e25b82de84070c7410143c5803e2e3a022c59300890e3618e838c82ab13540aa43c38a3a15221d7c30123b50eb618c841a87530c6c18f831d188d0e9e18d831d18890e9617880e08717460c896436d89e60db21bac0cf29210db617a80e086bf13d417980e086a70d4c6f984411bc90d4e221843f1bcd0d2e1d18d16865f37e4176c43f1c0909d61d18d20846f146c64141e98a36147c63641a1864e01720c6c57d10b504c60d091d9099d0196600854080772db43098b0e80472d4c21f8b5480433f8c098869c803f007c032815105520acc0ac829f056e008401d802280430cb40f282751a76005c01081c481cf2ba4a238ada80df2ca49228b7e80cb007c0a8806f01ce03a4593818d00ca0a7c176406f831a007c19882370a621d0439f85cd00de159c0f4931b060a0aa41058eed04210bb611b89b484ef484c1ba821083cf07440e5911a807700ec03480e304d2071201dc305053e0aa419681e5096200ec90e827680470cb40f2830525420d2c2e881e705520a7c69d848d0962008c13bcf8718420bb213ac0e307a20aa40e242738a120ddc24242378566007a037c0e900de08da07dc70f01f5095623183ae84174c6c10542198a621ca210bc3e107b61674450420b89ba191a0f3c7110bd211ba0e2c1e5060a4f448ef41bb993e349c5d841b38a3a147c650418589ce06120c9c7b7231a1eb48c8884f23a906361a4801e830f08542d2820e830b139479f82ec82d313cc2788e4e82630bec17c8bf0821b13d425f843c81ff0f9c0678192803f007c5ac40b7878a430c89e85f30b920eb2033ce210982383202ec0cf0ac9011e28583a6806f0c248d440338a62186c31080ef05ae48aa014cb9f09862daa00fc0290a72059c019803703ca0c2412b85330a2e06347a3801e8067007c01980470a7200a401b821905621d7c0cb829b0d3e441c2fe80ff071645cc5c68b9f0cce2e82023c539005208640b3803704ae0c2429c92b5096211a4158875f01d2111c02e8395021a17a4018818f06da079c023898880bb14e45b1839f233100ce29c8029006e007c0b38033067a162c3878b7b00ba1b1c36585e900ce05a40f487dc80cf1d8439784470149017619e870f081a06b40c287608067019c0b3401f8a7200a40b3803704ae14cc019846325b612b42e9805d0672145c9258019002e4adc00f848919ce09d4105405d8066017429c802902ce14cc96d869f220e06447e98b9a80bb00a429c803702ce162c29992db08c612b42e982b1061204c422b8f0700ba4a6405b80c282634adc2c540ff86be17fc15e906c80e3174c2e383e0806704c429c845701fe064429c802902ce00dc0c3820b04ae14cc28b80330276123c0d9916921da43e45b180f9074a430c02a876700e106ce01b80290a72059c19c830916f6079441387610ebe0ab413a81b30e5e1b2c12a41b38fb212cc08b862120e903fe09880290a72441c01b80ff00ba06448b48429037606cc2ff41bb8a7200a40b38b7b006e0c242c5833d018605a478381e90c0a4a64139821680bb059c5bd92a30ec21d7c197805d0b15061618487d9096612c408685cf2636472c0e2907480bb017436386cb08f6257417081e9030a170c1e183a880bb095c3ec84b1021a173c98d8f0700ba257207fc1310a7200a40b3803703e22d8c8bf91690ebe0a6c20681bb0e5e44948b180ff217d08660b3850908c604b429985bd08c64ad48fc9363007e148a0b4c58b035a030c7ad8f0702d1080e18f831918d107ce265840480cf162c7838f5b0d7e1f6403384b1021a173c072805d2636020c1a941c584ee079a0d7cc1d0982302a098c2b1006d02962878180806f2d64014853902ce2cdc5be8037014a) (q (ReplayFast.packedGroup 6 0x52440678e0489c7138c6f2452183a6324c0e985750a26055c29c85210ec231c418d8c9d1762327c27a84ab1942491c63185790aa63f2c3fe866319161fd423193630b1b31ec20d8c828a43074c2ba851302ae011c2c68c9d19162ec427784c105e6320c18d85208b1b074c638458998f215fe2208c8289ab1354638457d9c1a101471045758ac2355a2b9c7ad033d083617984f5063a147c1064569a88e3a846ae805b0205159e08e838c8ac30ac41dcc2a907710f9623183e5010a1a421dcc3b91b1d152e18e851f06bd0ee60e983b9188a147c2798561136235a45eb831d05ea4b64121918d230205140cf87ad0a95067e02d819f026915860ab8b268a270f1468543b985520ee2042c5310e1e118c74982570256055c2868af11f2e007c75284ed06e60212270c51f231a22ac8c081452862423c1358113084e144a081c2fd2146023c09a803d02050ee61dc84e10a4f363c25e8d8889c3074c622851f164e055c6b48bd7063a0d7a1dcc1d3188a364402383b9008e149c6ba829b0a3e14fc42d877d09c2055c6b48d610af22f5a293c0470772149a2aac0af01e9149e023851f1ad2361418e84ef06be03845eb82f10db23402291c51b06bd144e01e835084c3197c130414b825a052c3f041d3829e074a27fc00f26fa1f620e9c15103a62d6227dc85105bd015e02b853e89c3007c685446997e22f9c5e18bef08d22fa21e4c19d1a4e02341e444d99bd212f425d8dec897f18e47024407897e101a268c2651b850d6625e8358897312dc25e8c0888d7146c220846a831f383470a818f1c4512768c882be83a7053c0e94491a23a15e2245c4bd0982301223fc23d17a511d611f8cf488bf112c17543bb847a2f3a0e9cb27166e07e41dd81d280db147403643bb803e2e3c28c814d220e0eec29f885b0efa08fc57f8acb0af20a6614c8b4887772e3c1d8c4bd172d0d66351900886af13d42788bfe866f08f458a42c5897a0db20fcc2b1166d07c611f8afe83a70cfc685418f8a12094a0c0c5310d7e12ba083c5010e0a02e402f81f9211d006608e8d7b027d005e00c801680e71c3400691a101b201ca019c18f1c3900b636a86550ba6148a004c009005a0c4401980af0c4a46d40a78180801300cc0048107005a065c3a48e1c820f058470f403382c200ca004c14f06ae00b4188800902ae0cdc2ec80af0c4a46cc0cb923b236a198c3a28e67193630540e98db880130d5c19b8c9909720bcc0168197067e1d7c18880af0c4a46d41f8886103e20b146be89af1abe1274294857908be0e343fb87f9231a1eb40a280c906b2360c27d905b026a041c00493be858b00b418880af0c4a46d41624357829e0d5c0168337032e1d147404357876239f210cc219053611c41ab43b189720cdc64c802d032e1b7419f875f01da363401681970dba0cfc3af80ed058b0bcc1628e5a86af15c42178646866f0cfc019425b84b64fba016c02d02c23872171c44b0ee507d622580f4805b0eec6a68337005a37740ab8c131d020b8c6db898b1cea011c73284fb063e0bc476a908f0fee07d40d442e38aaa39f42198e7505e23b543fc87ad1dbe0ed4732402d829e35340168299048233ca016cc99005a392c1ab83371d0235346db815718260bc4270852b07d23cac7458e750fee1fe4319918d11561eb46ae82b51dbe031434f8e6505c612c219bc357005a392c19b8ddd0776055c609907d023e39f43fb918d0ef239d405282731b6e172c73243378ace353204ec337013a186430f867b022e0ec21ddc14f19310d5e1ab8d8c866f149c04e85e30d1619041d8407f8e8a3c4c0ba86831e160b4416792310c3201fc018873d0b8a1c02171c381237606c42d792dc814b029430c861f066e0b5c33e8474814b143c83a8527014a1a3432083ba84e7118c287848704e619ec19b4103820611fa10ec44d0a1e1c3431f86410b7e045c0af805308ca4a5439a848109160b8c092411f86761d14789821d023e0b442488117070200c2248c7450cea48c210ec56f0c82087203cc33b0a6212443a186410c7e029403c861f08ea0cda248c3130a261b1c36585bf066e0e0430f80a4805b0cfc016445f8276361c1628e5686af08f46a641d39eee3b7c6af81d31ba10b161ab845e84230b640ebc2e104b201ea0e1c41d003900ce725802d9c3a055c0a78033005a063c64c8c1305e633cc1208d4d03ae37744c58ed51cea0f2c3fb418f9b1a08fc679402d82ae053c019818f054232646098ddd05e60ae42958e7d058a00b20c7c14f0066060664c8d8d06c2396a077c7450385026618881e5042246d419d870f12c2063c04c86410c7e03bc26c818084e30be413840339c3a00cc0a78157182613fc2488e81193213446c685611bba39fc2b48573056236da2b9ccb1082e39941d98e748ad339f41df8545061236da2b0c14f193239fc18e85491b6e14ec270c2a51cf9134672d9245231a1fdc83e44919a9a026c73f4033806638721e8c0c5095e1cbca0f403389723a042b0814f19320f440768ddd03ca0c7418882f30e1a0d041e084170ff2023473a87ad236a061c29880330c3636dc16b8edf25b639921e8cc991cb63634922918d0fee0bcc22f41c38676070c26894390e7e18fc1e840ed83ca0cec188800d01da036424891b5030e097423d811703621382253c463094d159e12082a119e5) (ReplayFast.packedGroup 6 0x15f4427918d007e015c0b08121035e385c14d87791b8906be0b08e1505360e446e1412190a21eb41d1805702c202946fc40578a3e015c3d68851080a46745c78477172d015e1588005800a0a9c2658b5b014a0a6c5c78391167d00fe02b803f00ae2f3c090805705623514180851f0486353a090cd5100af075c0d78bb103ae04840d781ed1f5208dc02b41ed835e075c64f41e78e0e0aaa0d7c1af183206bc0908fa917320584711851f0a7e216c3be824119ee15e41508de0835f04847d4851f035e2b2c0b08bed03730c741b641af8a3e015a090c12103ae322c0eb812109820ac464e41218562048428f845b02c211a417881b9035d072e25c848b182106e660b8243180d04867d482b1024106de14d8dde834b05840b8c2a70009048614d945d02c2048417e851f02e2377c1218dd482e30bf428f82630646019c05c918d028605140b88e69075e0eb20b8ced504861fe4535857282ab0ac405e41219cd6130474140bd855a001203dc51f0a7e214409487050602090c15585ae80f301246a540718b4214fa02ac43b03220bac1cf404b89e613d45e94049896e12f46a3403f83ae30e2002c2a9000a00fc02380490bbe0124002803f008e166c2cc404983ae0aa414d85390606059c002803f04ae0124023804b167e2d7c5ab84ef288e2d6a025c1d705520a6c29c830302ce001401f8257009205c402382030096015405e824103d6409c58840558a3e0d1429f80e1109e0bc41e58cb88097015428f8345074a32a2024c35b00f23a940dc8269067634ec272823305c207b40248641094900fe154853903ae059c002829b171e00fc36a807b0baa2b5402580710242262c2e08e28824336fc6e484ef080e06da03dc5390ac500fe1548b8f06b60a6c0eb8539007e2b542d38b8f00f62d6c59f80858646047410284c904f101ee5c7804b00e3015418e8519023a09e41c684ef05e22c4202ac241160d012e0258cc7199e0e44665404b8a320d1418e827901c20474300403f86763a74347840109120b8412c804b0826168c952807a800b0aa429c81d702ce0a6c01f81550eb6087c578800500aa02145c78f990592103c0908b5b0986079c9d185f9096201c45a841218552075c14d8055010a2e3c10180bd07963ebc96c4085897a08546e2898b1c5101561548ad4800b098c154853903ae059c10f846d02aa1d6c01f81330536086c86590ef21fa015407c80050f3a192499f80850242072c7cc41218daa2e3c8ba811d093e456424681a5224d021629c875b21fa02140904155855214e40eb816702aa087c578850d07c9087e154821f0bbe00fc2cd821f855205c42f0851f0a22147c18e8faf01c105c615481d715a9055615481d705362e3c2f98085097a055464e40858a3243f456a8085023a14fc2798de082ab2d6c28c8b4b1f5e159a042c519109e46343bc8b3f063a0db45a6403f8552075c14d8155007e30ac2fe403f855214e40eb81670676021457e85311f161cfc10f863f27523e6401f82c882ab0aa42f940fb896e12f46764085855214e40b38b7b06060a6c30281710a1a0214231815501f505c60b88ad50a3e14fc428885b23221df465594850a7a0bc465b460582e22e3c165853f109e216c8c6877d0c0a331c3bc8c248c0b2b54a4287790c030bc465445d59cc6322425b84bd1316375a0dcc48d0baa06e22fecaf315ea2c045828173160516b625b84bd1cd10c2e57390e917350c0e18583028a232d6c2d68b5c83af053c0eb43aba2c244e48af916322a243541d585108bef12ec7f745f38a721d8211ac23522dd17be6ec82651ce517b627984f51839072e20781ca8bd312f425d8b6684eb09d46ff45e784ca0ef45a545e38a72169e25e8b908b3709042d344cb89962d4a2cccb0109822bea10ac4bd03d7090458a41d7855a05448f741878e1e0cec4b08309015e061c1738024830f0c240f280af0116170c10a818703ae007206bcbdb0b92343204fc0eb07c617d42cd85990ee5022e0f580d707da027c04545d7889649220ebc0d903ad0b2e28c82ca8bab175425845d19942318ca238c9c892b45a487c849522a9079e0f38c268397072c86544e589ca34ea2e4c2fd09ea04d22e3c5ed0bde00c22e2c2df0452301a2e1c1e506122fda2e0c11d2021116e567845b159116fe154805c88b72ae422d8acc8b1f163ca4845bd990618e465045b7993a130464545b5832649122d9c01f15822d7404d8b088b5f0c0428f949104f214fc411819e8b5b2c2422d8b568b570bd43d041938602064a2d4c3611bcd169e58884c1162911fe27984f508fd169627a84ef1755165e674843f19c9164e2678bfc80bb0ac402e458f819e2df2290d18d0a274914702447597de13045f4405d8aea017470a823f055a33ba02ec5750a42144c0ab847500ba163c179832707ed163e1938c1905ea4b648c69245180501762ba83270a3e388c7108bed09e60c041218e0d0b1e130c6f58e93065e0174702458f89e6163a23ac5210aea144c0ab85930b2e16942d382ad08e9169e26080471caa49148c6829b0fee15e46ea45a5982e13040238c068b4313d42cec4ef180d165e2ce8c030b2e033c5fe84f11f6d167627a8fb7047e033c1568ce88b2f300c0678fb709de08f46038581179d164e29085750a26055c7108bed0b2613040238e0c8b2713d42c7c3270aa7))))) (q (q (q (ReplayFast.packedGroup 6 0x12e0b08263000a16fc1d8804a81af35545e88301021e1ffa025c15900960584883404b82c2098c00285bf0ac201240ac80c708da0a6c1938279023a2d3402588cf0b5d031e13180050ac201242df82a902aa055c063809301ae08f425e829b091e13646e2899109ba1de206bc263000a16fc0638093097a353a063c26302aa055c154829b000a15842df848f09ea04d411e8bc1010a2f42049c263009205540ab82a9053600142b0832708da16fc28c848f292214fc13c80c7109e214408e918d0f5a036411e8bdb01ae428c04980f881b305540ab829b01b22f020aac2a904c600142df856102aa08f40b5808516b505ae14d8b3e82ab098c00285bf02aa021458a415585362c1a024c04904c600140e9856102aa0aa40b58157175208f45d2416b85520554131800503a62b5a0aac04904c600142b0815502d6055c0cf84ef016a08f45e5419f84c600142df848f009205ac0ab81cb02aa15841939491019e067c11e8be6833f098c00285bf091e01240b58157039615841939491019e2f220b5c263000a16fc2478b8502aa098c002856102d613bc0cf823d16ad067e0b584ef162105ae13180050ac205541939491019e2c3c11e8b5482ab05840ac910704c600142b085bf0092056424781cb064e52440678ac680970c9c13c811d157d0126131800503a601242b0804b09a9012613180050ac216fc247804902aa012c11e8e0a80970584025415584c6012427a8005009615841938161047a154a024c263000a16fc24780490ac20c9c27a9491019e34fa06cc263000a16fc2b0832709ea09e408e9491019e343a025c29b04c600142df81d30ac2012c57340bd84c600140e98c38809713d4193804b169612f4a4880cf1689012e27a848f0a7204740428b9104f10016158804b03ae02f40ab8bb10536001202bc4410a81001600280d9017a015c02581d709ea055c63185790ff21eb48c884730375001606c8057000a012c0eb8c3d186a0a6c28d82f309ea30bc0aa8ed507b2118c3fe866326c61fd41ee8c3281b3015c002829b008e3a74426868f061a142c38680bd067e14e415680d882ab30ec61b8c2f097a1464275405780ae012e158804a82870cbc2a0410f913e229c8c6877b04d102e63d6825880970a6c087819f055a098c002815502ae11b40f38fe3009605ac3fb87f9231a1eb405c84490ef2303a05cc0b91bc2105c73c404b821e098c002815502ae079c7f1831d033e11b40258d5103da050c8c082ab040a2f447ca8bcc840b0c7428f825925b1079e0cf82ad000a05540b085390e1a142c186868f109a3a7406cc0d90ebd05ae1208bbb0af2332206cc33b0912121c20785a309b6139c23282d304fa045c3a18577052218ac274808b109203640b5414390b61df483e8bce821f0a6c0cf800502aa055c0b0851f040a04d427a810f042a150429f821f0876136404d82eb1bf63e546fb413597de2f6c0428bea821f05540b08005033e08140ab851f021e150429f84d913220cba087c84f231a043c5ed877917d5043e42887ad109e463428f846d04c60bf409b81350126023c0f380f9828a050c02d80f9021e1e7416a89dd023a28020cfc2ad04c600140aa815708da011c14d82371fc6067c15382ab017209161208bba817313cc18e851f0172096412242ab8f5a1fe43bf42a7848233da0cfcfe3063a147c236804b03da46040a28d51179e34444c9819f0fae0eb211bc263000a05540ab8161008e0e5c231851f08da347471182ff046e227c453918d0ef6370c5f6832304d3050c12cd18d0e0a04a40a2816f033d08de85284fd0cc64d8c6fc421f9c323e547134215909e46346e187791c29081668f8d0d010a346a0f6d18d1fc64b620f3c3231b8506de3bc8366810b12f404241a583224c341ab854082e3319c6528265192d0016158800502ae02f201fc55d1c4d00160eb800518720ac401f40798322150201fc03f000a353c2608d4480930124251807882db0cac1ac403f800a2f3c158851f09ea14fc42d877d20fa00140d28d1c800b075c0028bb1056200fa059cc8b096e324a052c3a30f5a328442882ae807f075c00285b703ae00142d2803f0536174201fc0b303ae001401f80a50536318a052c1d706320d7c1c182cb014a31ea059c00500af075c0d28c70800b015c00282b10165001615880048243147c27a910f0a820c74270816d0351001602b8005024239a4736841105363752090c057000a05c42608e85036e2a7427a831d05e2147c10d910f0a8213842b5405780ae2fb40b08aca80af015c7068161170d015e1588056820737e41d187ad10a20bb42a0405780ae13040338161172d015e00281d700ae2e5c0b08e2080af13d408181611c4a0caca23835900ad040e28f84f50a7e21443d6884f115646345cd88f3061615a202bc51f09ea14fc42887ad05fa04a4a48827900b6040c0f38a16800b0ac402b80050167301c27780b30982305a059c31d05e20482002c2b1034a015c5f48057007e0ac4002847509820584566400589de0ac428f853f10a21eb4002816117d9015e01f82b100ae0c7405981711cd212f472f80a5035f0e0c72340b380ae13d401f82b10a3e05c426084b71cee029472683a30f5a21440594171863a0bf427a81218a3e038202bc2b100ae04840b08e0c824305c45ab4057856200fc02b81610a3e) (ReplayFast.packedGroup 6 0x4201ac8ab00b604a4383872d0e56109c2dc80d30f4e00d40d482510f51034e0ef81e101a5004618e851f230200440a2403582521c1c0d487a7049e048a010c021006a036407b81091a6e351476f87ad10a2042e20d8d3e8213008401a80d9063a06bc5fd80d901ee147c76f87ad0ff2214412085910a8204242cb82a11ba5042620d85970542373a07bc005017e36bc20d8db281b32f3c5fd80d90a3e00742c98540806b008401a80dd85e60c741fb401180b611144128795267e004205fc2f303f500d65e78021017e301c01a80d9012613042af87f9232212d460b811f183102fe60380d90042007428f84ef0a820c742af87f7231a22ac0a28c1b1d2a300a00ec85b0efa1644120801c806b00d406c40b7883631ea010c00f004200ec6458edf02d61eb461c80898ff216441208c9d18520a8c631408789aa311203bc0691a3201b676f8d0280d30e8c2e48df50212367201dc00f176100d62ce802d863a147c17780e080430014629401d803a0a84224401d848a2ed2007c151016e0534036800f005a053c010853908ae0644316801d07661d8411a401d805a053c0c8853908ae01a406f806d000a003c18a8021171e13fc01a80df01ba0cf4387812d288a31041b983710456007479a8116806b14640168c01029e14e42a0849510a2216c3b086ff0efa0a942fb87ad000a2cbc27185911691003e016814f017e008429a870f00da04b400285390a16115c0c8800f0076100c03b803506e605fc06e808701ee030c3ec93ef04b6119c12f869f09da121c1f781ab0ade10e49f982bb03b640ac0cc8d091a3a113c6884083869637ca01ac06d00d200d42318384806b0084036802d0a1600ec0a7853908ae06440078069010e037c10d84ff029e2e3c2f4814f00422e3c3ec802d032214e422b80bf22a2458c85f90d50b76020c150828f0bf644942fb80348107064428c81a510b61df40028082810f14d4387812d044e13b4233846501ee0dec08b403b829e00b429c802108ae01b401d817f01be0954a22403b80da053c010802d0a72115c0c8800f017e01a406f825509122e3c27f868b0cf6045c01087d9018610c4002806d091206ac01d83ab097a38ea034c17f0041003e1d98745171e06b40078494805b0544036814f004205340028539005a0ecc034858a805b02dc002802d004201b429c810f062a14d4387812d02fe022408587612556030c40c80870515042e085827a821f14243ec859502161224243837708ca045a016c14f1a160084016800f067a14d403680890d1619ec08b838100a62f1c087836b07bd043e010853500da05fc044868b0cf6045c1c08053000a00b406181ab029e14e422c80e506f203dc9f782e11345039612591f8816f053c68540898a12121c244846706f2145a041c0890a7217a422c91510712020a044cb55166616445a2408396a22cbc2c88b40807702dc2188364805b053c68580210fb201b4320863f043a014c1688489252a0ddc08b402182a2020c036810f029e2e3c0a6802d18020014010853325b61a7c0de80890a2a008c18f906d115e22ac8c88719007610fc5868b31158a049c13381068113020c036810f029e2e3c0a6802d0a664b6c34f81bd18023f4c2d98b52805b01b4087814f171e0ed4016408382a2070a034c1250112118c29984ad070a01a40728d3d07da020c2828f52838701b40a7810f171e342c092c4630672071c925408988c614cc25692db0ba604b438681ef07d6014c69e917d070a049492582cf090100b629992db08c612b4096870d0a164c4c016833504b60e140348089038500b629992db08c6142c0168486838f3a441c241bd829e2e6a0ddc3e916e5043e0a8814f021e00145cd8b3702ab2d641f48b96821f053c0878135854a2d22087c14f02a2026c5cd80bd16b103660028bd881af12ec71d40c78d060b8c1b5844b01d6187c241406d829a0364036814f000a043c0a8858b018e04d406b816b02aa2d6a09ac0c7029e043c036858b000a04d40e981551dbe1eb43fc816b033f06f4594416b9dbe1eb442884c1033d04d6063810f029e01b42c58005026a05aa0cfc1f3038d05ae179809b1dbe1ebc3d687e70ff216441a082c304e22d2c0f582a1160104d60a88477062a04d20aac151067a0d8c35f84d7062a4ad404382a5030904d619e82a511221afc04381852569043e0a78b8f05be21443d6800515963b7c59b406d80da03660a78b8680db053c036815116b1035e0a88005165901b606384ef029e0364087800501ae1eb4428806d1632068c12085ff05462c1206cc4ef01b2043e20f809a81b3001406b87ad0ff2036407cc591169d03660028b3c81af3b7c59e40c7829e2b2a05ec2652306164204dc005166d024e1dd8bd68097099470a404989a22fca002c2b10096098c00281d30092158411e8c7102c2098c00281d300922b9a025c0bd0093098c00285bf018e024c25e804b0bda0122025c263000a16fc04984bd009615840ab83371c41012613180050b7e024c25e804b018e1584024848f01ae03645cb823d01362fba06cc4bd047a389a04dc4d90136117c6fd40d784c600142df8093097612f40638561064e0124236851901ae34ac33187691a7206846a040938096031c13180050ac2024c27980d902ae2c5c11e8b5c81b3024c02580c704c600142b0847f072d)) (q (ReplayFast.packedGroup 6 0x367c6d48da50656131a00ec32b064e35b2008c10909ea049c01d8011018a003c00281e9003a011419785650a820504163832b0646213c42880f723da1eb4041807700da345468683e7086e11c43f884991a3501160228109007600146d18e051c4632c4706811b007604240028da3008a388c00e800f03d213d400880c50aca150419188511b8646448d882a51c4101160858105003a00ec00781e90212004406280051a3a368c7028045087611046f5808f02463832047c16b1dbe38843d5811f231a49146b4404585fa13d42b2854106460c9c4288dc31ad21eb415281371dbe3884046808f1c1a092402284c31bd5048e1b583db07c63a4c1d041218aea3b7c6b24105807604145ac411b887611041758dea820b007401d800f03d2042427a8011018a001468e8da31c0a389419581050aca428c76f8441011a38341248dea803b00ec00e410b801e487a084cbed0077003c29c81670212042c01d411797c212d45ee410b8a3e0044062831d028a46343fb80050abe2f62008c00f0a7200440b341058f561eb4063907a8207381c6b580691bdd03de13a8dff087a382206cc5a91ac5035e6b68df100d23822069c32908a5031e8c688ab0b0d03067e3822320bd02966d884c31b55025e22084c31c89009e27881a08043312c20d8c4c802b31342c882a518b900460088027002a00845f68d69005b37e427a81a11c09008600a8027002200840168bed1ad201fc27a8e151d26024e70280691bd500b600a80270a3e004401684f50a7e213c8c685131ad10056013851f0022008401684f5002a347408184f508da01fc70a8e931bd6130c7028e210882150442883b5031d01fe25e84bb1c4237ac063845f1c45005601684f5004e147c008853f10a21eb400a8d1d00db0e8c6fc4015802a00b427a80270a3e14fc42891910f5a004401080051b4634741e9808f008a388ca1a8e2107660a9410a40459c0a13d428f853f10a21eb472983d3011a09246f5844114120fc4429877710aa206c42787e900fe09cc7108e1507260e240368dc3069e20341508ccd0bba1bac02283ce80db033408d9000802b00b4013821b0022008423684f50a3e14fc42887ad109e46340028da31412347471283d31ca60414080832b20e240247508d5d011e016c1a88015085a513c24d86530aad00b60088bec804f003c0088c70803b003c6384011804200b40368011012613d400e8d01004e354c04b8d37034234fa04bc4f5012e35247498d3f00d234a204bc4bd0976353c694807f08be3542013cd0106c234fa00ec021005a01b40088093003a009c06080d3012e3a4c05240d3898608f427a851f1afe363c220807f0a820a0c6c840c18976123c04b845f047a149c03f8d90812f08f46b8401d803a009e11e8d7f1aee10f41d1401d804e0294749801d0986025a052c23d1b11025e11e85751b1e364c15280d91ac1009e25e84bb003a117c11e8d8f018e364200ece3f1c5e0d846b8401180da00b401080a5003a004469b907d0ffa1fd40854011863a035c07b8011004e045c23883831c91009e19d831d025209fc06983831c9e392423183b30a6239349d484af0986174c34f86c704aa38b4227837103320184060401181ee13d410d8123022e0a8409081251e56025c01380110fed049626182a5048233d2091c31d01b20e0c72840d7882e048c25e80d704820a8467a4123854a045a090c24119f1045e6e78dd3087a10a200ec0a5000a2f3c5ec8bfd003a043e20d8c02814b0294084c0dd00d9035e25e84171bbd02d605a8e77098638d205ac4bd01ad015e1418056814b01b40168021000a2f3c5ec80a5016a303c2318273030230641e68c16816b12f425d8c1717f20dac22591dd048902965e7806d000a2f6400e851f005a008460d80a5181e3a4c5fc84c31806305c220854109e60ed460c40a5897a262c60b844905460912036c02d0042003c0028c5318722ec40368c7b07461eb4044c8510b1901b627a850900da327c22f8c790976324c23184c3038a0222036c06d19260ed464e84c31d2631e2036c4bd097632740638c78805b01b4010802d010f13d42788bfc805b00b4007800518a600ec61c8c7b014a0e8c3d687f910a216441148c6308e2324a036c06d016a00b404340b589ea024a043c06d001e021a036c021000a01b418e802d09e613d45e78bd9183200742a1843b016a2fe41b580c701d60f8c60b85db21b21fec3bb86eb0cc60b8c8be861f09ed02d627a8441180500b628f853f005a001405f8bd880db003c0848021016a003c0028c5318722ec463c82ef08be327c2ad8ca104e60b2c070831900d902d6007857f0169042627a8bb0816b150c42d877d001e00146298c390b2201b61208c63054230a2034c327019e11042b2403586fa359a010c0350042003c706800517da31c46d18d691dbe14843d540358042003c01a8e0d016a00145f680690f5a2144638851f028501a6034806c806b008401a8e0c80cf125c7504035804202d4084800f17da31c428f84c1096e086c0028da31a3a019c17b8edf19621eac3d68e23231a214408f85411c4a0cac6ae80351d4104260108e0d004202d4002800f18e2147c29f88510f5a042476f8da2821300845f6410783c6491206cc2f30b2204843fb40d385e60934083401185e60c7428f918d115604840a2872d084e) (q (ReplayFast.packedGroup 6 0x443c0668540807f0244261851d001e053c03184f5288e14fc427885110b646443be8047007e01f4195897500f6378203ecc710956327a023c06309ea1474007814f0a7e216c3be88510f5a213c455918d288e040419589751d4243a46ae8dc300fa376c1068d9b008e3752080cc710ba23cac04ac07318a502460b080911d0a024404a80630986053c71284f5075204040bd807b1d0d04061d480c706be147c64f4091812a018c048814f1c42327408a80cd88823972048c51d00c613d4261853f109e03340a7857506de0242066c4c309ea147429f885b0efa21448c88f2b019746c47114095812a3a1400785390ebe065c04a81750986150c42d877d029e3894060c06305e60ea41a04095801e14e43af819700c602540a780a509ea327471080c11b1d02962218e4c812b147400785390ebe065c03184f50986053c29f884f10a222ac3d68091003a09e4a4890e9026a01f40528da280fb22ac15a9431231a147438384f5024e0be40b583d31ca605bc03e803d0202032c06683508123147429f885b0efa213c4558c71021e0ef42df8c5280b7104427a835905e6147438381271e56423c135838d1f861fdc04880950202016c99c816f08f905ee62c817b0a3204d208ac51d09ea03042a082831b2902962ba84f50182045422184bb026a02920cfcca312d231520c7cca512d23162066c42d019a0324416834d0936194c230403f829e018c26191b1007e38ac2af8ca4807f003c0a7806309ea3cac01f897518e9025e29f80970a8105ee63b83a906bd043e1d490d8807f3cac01f40c7a1b2466ca1a40198336093400c406382c2055c5f6810f029e2ec40bd8c1900c6031a0c0c2ef03f61502031c3cd182e147c1778181180e0ecc607856700c50606279866d07b2018a063c14f1762043c0bd8c19183613cc28f82ef221e15042c98c03087613cc22080c717f2227c15f84b5180d05ee0a78bb1021e003c188817b09e22ff40578625236a06020bdc00f02f606065eb831d18060ffc922417b863a147c17781e50056164c8a9410f83022ff40bd831d021e3064279851f099e0c5a0c0c17b063a043c60c84f317b2147c0078181026a0ac41628c16830302bc17a8309030e46d460d860f130a1332087cbd9001e06045fe810f0aea009c601410f801e000c0398c1b055a11244c58c0f0796213c0874181861202bc31285d90b0246d460b81430b4204d460184bd06e905ee0a78bb080071c3c19d80a712c202641db860f0c420844001919e812f110c04b4019864600620bac4211ca1007618e801c814f029c2e14167891e16fa0a1c263077104be0978558828304b41bf413584c616fa07ec0fd04c1045618d854e820b0c84140409b85ea4b62009c2eb06d610ec2a088510f5a46440a1400f820a003c58940119d92004a007c011020a003c0a084f50a3e06442a088510f5a0e8c5b840118022041408a809b026a00145cb8b99166e3a4c1a18b8e80230414007814109ea045404d813500222e5c0b38b9b06560d647498b8e82cf073c26d8e90813f112c1b5809e82870f240e24135820a2d940078141020a147c0028135022a13d459b8b9709861dd48d84135820a050c5cc80110566026c2858011060e04140029427166e17ec0828011172e04d457f4143813600447b88105173105060088159020a2b2a09ac17b0bba0d2488d400f801e0414573409b813604145c3409b8022056408a810501362e5c0b58aca824b2ce48748b3c823f2ecc2598bac822b0adc008410582c20042047cf2f272d014e28c851f18dd00a60298e0c802300a408a810509e2023c0088005166e0c7428f90d90ffa1fd403c40a38a32028a08ac011011e2dc2084c31302e903de0dd8b3081cb13c47ca40d1931604d2051c4bd01c101be63e843f190d019e81187170cda3832029c11b1c4500460088029811e2d62008c011011e2c4a008c02902120044002805300ce14c42cf82c908c63e6414684ae80cf014c08481050a3e023c0088b8f0282019c5c783b10a8610ec5cc8313089a0e7c1b5876901ca0f8c33d80eb0c32171c2fa40538212041404781410a3e1022014c109020a023c002805309e6147c178806f01463a4c0a0802907e61504255811501a1028e1fd84f30e2a17c425583d480df147c5c7814100cf0ec41f9405382120414178808f002203dc033856b1d260504014846305920c7428f918d11560f0c1eb8145078e4b7425480c50c66014c03780d116c20e742a1406f85e20e2c18e88ab078e18cc28f918d028a0314063823d0a86130c59091bb1681014e74992dd173a01bc1ad838109d2014ca198399014500a65c1802906aa2daa033c005011e04140848b8f024a147c178800503f62e6c03387f704820ec429f811f068a1ef445990e90bce2ce40d3819e823f147c18e81450a7e150c21284a1172d019e8c688ab018e019c2a140f782120414178808f01ee07ec5bc851f080a2dfa07bc141023e03dc3fb411f863a147c002811f045a050a07bc00f170e147c0d180f7018e17fa0a0c85b0efa05020a1cf2b166905061789484824b2dfc5c183e91665047e86c8b3c82370da416f410b854a0d9a084c08f057247ba082c08f001e2b9a07bc4ef0a82150c26087b0811f055c00840838882381203bcda51b4202146cc406d9c2205ac71340459c56384c6588da88077) (ReplayFast.packedGroup 6 0xa6c04a85790ff23b347e7806f02e9025662f8c6718ba04c462d40578042018c016800f00ae0072010c063005a003c00e814f03ca00ac04a80ed000600840c68c48812b0104031802d001e00740a7808f04060bcc0d98c6307163244260835e811f053c04a4041805a003c00e814f03ca00040318041011e1c3c19d809b014a029c4b083b7055a507c117848d042e03cc3f693b4814b315c624845f0af248fc010409b811e018c007814f09ea0a84238829b18a2315c7ca8851232232cc3ff8ec50f25023e031800f00af053c27a808f06120a6c02b857918d212ac63340578fee1fe44558ecd031e44b46334041805a003c00e814f0082000c62940418a721d7c4268c52805b053c638814f00c613d429c816b005a015c3b081150082323c2d88c5e80fb02bc09181f4808300b402b85390ec204540a78001021e3a4c0204057805a018c0a784f500fa3282016c00f003a053c0f2802b005a03b4020cc8318c6010405b402d8a721d7c007831100c605ac17c8263003a053c0f2800109ea3284645831f07d20e2c285908f1926318c8f5808d083a0a849e8401d82c2007404d8e21003a397403180570059026e00e8d8e80b30be43d0402d820200760b080a5005a15d405f81351b4600b42ba80a5017e04d4193851f0002003c0608daf015e112c07a80c5003a05148c6809b1b750076000844b001e02bc052802d0aea007405c8625236600ac4b293b3085e15c416d80590c8e1d0a05cc00f018202e46d740c1804e36ca05fc063064e12f427a9491019e3e5442d877d01c102960b080a4816b313462b8177189d0296016814f18e215d40a780bf18a500b60b080a5016a0004031816b01ba3834007802d017302bc124402d80c6037401640b582c2029403180dd1ad102960b08001029e3114638806302d6322c03184f5063643643fe87f5211e0234124858c80bb0c6c051401d82c2017400e8575014a04d46de83611b650296031813b09ea3e5442d877d0182029200ec05d003a031c712805d003a02e406380630a721d7c007801d09ea02d40cb810d865e1aec25f8d68818f0fd403140b980ba007403184f5021a029202ec0b9029e15d40b7805d018e0ea41948c7682df053c62940c7829e018c27a8359194102e605c80c7029e31c2063c0c700c614ec0a1c14f193d043617c84f50145031e06380b9828602e4194810c8287053c1d440c78a721d7c007819700c613d40638493065e150442788ab01721cb425f810d829e30fa063d0d90ffa1fd40a7858c8173053c63b40b5816a0d844fb80111c0d02d64d080111ad5029600e84bd06b252446b680cf1c11023e62b84ab18b100060008161011d025e39784ae811f023c6f5805b81ba018a02bc2f3064e147c0678fc2807f02e43fc400182c2018c063814f00021ec401f8e2109ea3a0c02b8e5c807f000406380b5021a018c007805b029e00fc3d881e509ea14e4001802b014a114404b856510a203143d680f5011a416c1e98da4816b031c007805b029e00fc00087b10a7203b43b092471c423a0c05a81b8821b0c8c18e8dc4818f058401f800f00b6053c0008c8508821ec403184f50a8221440638c550006067a063c03f00b60004007814f0f62018c27a8c850882150442d877d18e614e40868591191a319407682a1018e11c43b085fb03060e240df915a800305840b7805b0002050c03184c3001e13d428f853f10a2152c71189691b4505be000814300c613d4261851f0a7e216c3be8851232246c42af8e22828700fc02d800100c613d4261851f0a7e216c3be800f01da000c0a181499b4615e46cd4143801e0c440f2802b0316000c076806309ea130c28f853f10b61df4428881d0fca1eb419d82f902d60f4c04682e7236a083c0a4817901fa157c066cdf91c0a370c706942b0a16134c7d1400182c2130c007805b029e018c29c8143019a1d84000816e82eb31d42488c6682df318c6418c710632148a000c14f00020a842fd818320ce46846294143898600fc0a7806309ea03340a1816f09be19a463683d918b905be17c84f518ea321c2b68c66828714e43b08115829e491c087cc9f0686324a066c03f001e016c0a780ed0199016e0b08063021e016c27a8d8f00d23972087c05b0203053c64e40c7829e32542388c8c80b7016c131805d0286018c20a885b0efa13d4063806901c3381483e8062818f053c63880bf829e08fc1568c2880b7130c031814f017e031c2a58da300c613d4261805a818f31c464f83a7018e314a05fc063098602fc2a580e0817f02fc0a780cd80c6040442d877d019a31c2080c06309ea11ac64140cd8af2318a05fc0cd017e038603184f51ad201a470240bf80c613d4261851f017e14fa066c14f18e2314c03182f3098600fc27a800f019a46cc10c82cb074e0382066c4c30316150c42d877d074e4362048c31b06bd016e28f853f10a246448d88102807f058401f8e3f007e38ec29c875f007e0244007814f00c613d46f58c7905e60e2c255831f1b9a38f4039805a8123058401f8e3f007e38ec01f91d30a721d7c03184f5001e02441ac813500b713d41ac8a2d1bd636b4008805b1c7a065c7164091807e023e0a78c78807f058401f8e85007e053c03184c31c4a152c650403f82c200fa03dc51d09ea1152023c51d09ea023a01fc03f00c6147427a8e2105e6)))) (q (q (ReplayFast.packedGroup 6 0xb4031800d000202bc015801d089603d40628021030e388c7068cb11b4500867118e250a3e35740c98e0c803b003c00181e5000200ac00a802d001a147c031801d006a061c01040358a3e13d42a088511c4600d44b48044806b079428f84f50a8201ec11c8850800300540078003005a003428f806309ea0cbc2a088512322000471183011d9a0c240338da280030004006851f00c613d4016832f0a8221443d68015001e000c09980ef006a0ac41c74035801a147c03184f5005a0cbc2a088510f5a213c4558015001e000c4ba8e0d1b863b7c02583cb055a368a00ac001001e00d402080af00290106000800f000600b4006851f00c613d4020832f0a8201344284041805a388c006851f00c613d4016832f0a82214440e80030002003c18880ef24761a0c30780411bfe38241fe835d09110106000800f062248ec001800d0a3e018c27a8541109e22ac01a81e5005a0cac0da807b12ea1a7c16c8dc31de6012c258839508f500d60078003005a003428f806309ea00d4020806f10a2150400ec01d1c090106007800303ca00d4015802d1c4500d6007802d001a147c03184f506a615044289191008200b4000800f0006388c0f2806c8063383425b8e14800700d402b802d001a018c00080510896000c711851f1c0a35a42da8e0c8007147c27a800f0856065c28791b300ea389407486f90cea01dc22383e1006214fc1ca800306c235a2028c03500ae00b4006851f00c6000427a800f00e6016c2a0809300a101ce28f84f50856035c6f5807300ef213c42888ab0f5a50c425f8120806b003c02b80af000200540078001001a015c7948509005a018c27a810300ee035c1d9807d109e00d4152918d0ef2370a03ec02d001a147c03184f50a7e01fc70a407789ea003c79481030a12147c06c82a51b86262c01a80738106150201ac84f10a24634129803480af00b402b832f00c600b4006851f09ea150402dc84f10a246343d685130241015e0168057065e018c000802d001a147c27a8541109e463471282a51b861de41d9803480af00b4006806309ea0cac08640218042368a028c5751b2201446588d7880a311046b8402d80b6003200ec4411bd50056225836b081a175c20c80eb0cee0142006c14f18e2003c00e814f03ca0004031800d0056050c00a805718fe32c46268309053a3b340168c5c80af005400781e50056050c0578063029e13d428d8077089603d4039853f00ae02cc62980a704ae0eda039c00f00c6053c03940778a36018c007814f09ea16242a0807390a23b341848c5300c6053c6588c8a802b003c0f2802b0286018c0a7800109ea117c2c4806f0ff221442a0851b0366061c00a406f8a12022c05787ad23223b3465981c50412119c1e480ad27da4862006c063001e00740a78001001a01bc64180b710a23b341848c8b1962314a037c089001e01368c88ecd19661ffc10382090cc6122415c80ac80830104659400d829e003464f814f1906000400780ef00c60bcc0a780b71916214442d87ad0efa3b7c0478203068100360a78c9f029e320c000800f062248ec307850b0d06018c0a781e509ea02dc428885b0f5a20743be905b011a083c2448487009a0d7423383b7001a03d4631843b056216441fe8c4a80db0c443418277091101063ff92130f2500b63fc83ac803b00740a78c710002018c007802d0856010428c851b059604d464383b3189a32c463f4041801e0004016842b00c63114020858900ae018c64f8c530122117c0b380b280af327c658845f1915010618d84f50a8216ac64f403b80b21502016c063188a0c6c64180b7047e30a4156805918a500866f58e2308de383200ec14f18e2053c0d9806305e631142de8e8b1941000e70184b71c0100060b0800100763882000c1610042147c031800f003a13d4001802d007600041848187065e15044288ecd1c45000600180410076008428f80630002388c180824300ae112c1758e0c80af147c27a832f0a82214442d91910efa46c40a440418076003c01680030042018c000853905361d849238041089601f431880bb1c1645ca020cda309ea147c197854110a24644065402d80763894010806309ea00b401d8dc30646003c3528603036a031421d8555065d00b600180630042003c00e81e500020ccc150829b01ba00b404f832f0a3e13d42a0807b10a236a48de8e2a805b01140168d9f0982011a016c4f508f201b2001c0630042003c00e81e509ea0c44015802d0676000c076803b065e01046cc8077064614c40c4818507a21592020c063004213d428f801d001e00b40f2802b00760cbc2a08851103a1f943d680ed00060c4417c816b07a60234173820f236a00940bc80fd019900b6007801d03ca00ac01680210a3e018c27a803b065e150442788ab1b8644b4712403b80b60082016c02d00820084031800f003a13d4039800d018a037401d402d8082003c18880630042007400085390a16158c3af91eb0c36057c0168dbd1b4610446cd404180c600840b580dd1c1a018c000800f003a008406e81e500560c4429c850b0ebe47ac390861b0cc6057c01682f90a3e13d4197854110a21eb43f28137011a083c0bc942b1b8500b60f28333054200340d8920901e2085c118402182c2053c64e814f18e200b4007801d029e018c17980410042015c05a8309030e) (q (ReplayFast.packedGroup 6 0x6c01480411cd9006e0028001181a307c08d8028800f007400d802b0052001c05e80350082375201ac0bd0891001e011803509ea0104114884f10a222ac3d6826507a636fc0468007001d00d628e803b006a213a01dc00500e100d6011800f03ca123c0028001115601241968f2f02a2047a015c023003a00ec00781970046079400085390ebe0a8c79d401b806a001401585190a7e21443d6801d0046003c18881e50c4a015c00d403b860e003c0f291b30c4a0a8475a403782a205c200ec00517f60074012800517f6007428e853f10a21eb401b8051056e008c00781e5000a2fec28e853f109e0cb4797815101cd00de00e829f000a2fec28e853f10a21eb4028401d800a0134014401b800a0152003c62523bd0016001800503f200a40108007017a042a003c15916b10016001800500360564014814d000e01a47fe8b97097a1a8c2f58358800f008c007814d03ca0c3c014812b00022cf45d08b9f16be00ec1a382e5000e1b32002c003006e0564189870d0256008c0008539001e00a40f2814d052a00ec002884f003a158c59880e51671007600e903b048d00160118001231a22ac00291a1024a2b6201dc02300022cf45cf8aed090a02145a740378006006e0ac802902aa098c0008b9f16be00a40a6806905de006c0318aec800b179c0024029801e000c1e2402380062c9c025803b00a600a40e980230052074c1778053065214740078003078a441c03080650236019c01b8059022210542a0863908760bac5b04037a20e0ca456386390152034c35d88af006e2b0a033cac916f218e408840658052074c02980610006003c1e283e900d9018600191070a3a019403c40238652003c0018061078a441c5aa8ac106b218e406986bb16a210ec01182eb00cd01b61e28b9915962e5c0208f29170d019e001800f16ba2d6c794806080cb0bbc19487a080c3000c00783c5158201045ab405b8002000c5af40558002306a029c003004101360008b8d15a201060208ede80970544014403b829a00a60018028806f10ec24e402b800213d42778c0c80532b9c593802106c22df2012c2ef03f900860008b9a803703dc5bb40059fae2b72000c0210a72009419d801b000a0c240f28001003e0a6c01580290056006c002829b004200041e28519169200dc01d86d916b22b2c20b8ae6807706440b485408057009400d80050536008400083c50562012c0a6802b0076216c3be8b4916b215e4565404b80360014158829b004200041e28b49006e012c36c85810b5a1712025c191009a4c342788e4c8077021c0264037909e46343bc8ae6805304b441382b1005100b60c88064805707943128037013100a63b0859501862064030401b8006006a012c00300360ac4012401b80362cda012c01b004a074c57340258036074c010800f004a00a459b86d9243d00a600783c5005205a40264029801e0f1459b884f231a1de4013c29b169100960078027003600a427a80250ede2f62012c025220d00a61e2801b0aea00ac18d8b370b0216b42c740278036003c1e2802709ea13c46d78e4d15960a6c0428366804f006c2ba800f078a0134427918d248a2df2012c6d90009006e0108001001e009c0128263005600a400d82a51732003c1e2811b09ea14645c38b490632015401d401b8042000400d8aca805700840008b5880530cf43a28b23062203bc0d686b70055009e00180670037000c0a6800f0052007c3b78b8f0a32006c573819109e6060200dc01b004a04245cc401b80b62e3c0138025171e006c0368b988037006c5cc802782362e1a00dc0250036009a014c003029a016c0108053171e00a40128109001e1dbc01680230a82213c8c682a5036e31c2014c05b004a012c0108029171d012e025806d8856003a025c02103d2006c82180230a82213c8c6804a804b000c012405d97de383c0078edf078a01063d684fa804b2e5c001807300ee01bc020806d004a003c8d98663078a12f4312831105de441c02e80a31f2a0b0c42888530f5a1f943bb826f0dce05e434f82130fb2023410e905b15750096007804100ee016c5c7806d05de01cc0379107009a0174051885106321eb440e8b270a16064488382e9062204b4131802500f611245a28b4301fa0f4c04684d3236901ee0f289a306220cf4096817f025e097406f847b0e4a04f475a4077800601cc565816b170d01ce0a6806f8006019c034806d15ce016c5c7855f0ffa1fd40c8930c80db00845ac40698ede003a033c021243d018e18e84f10145016e00f800e80af0be48c4813680a304e45ab404b81022b72020c02100020102022c34316b500b66fe876f072d008600182a9166e05441318021066214e40258749005a064422b800f056603bc1e28bc5008a45ac861863f0c8207448b485e501f501367ca8b9680970adc020404583ca038a020c00f078a2e641a18b96804305440018020806b0f1400740218042009e5938b7115ce009c5be4021804200b63a48197001d00ae29a814a804305440ac800f004200ac15b8003003e2e3c2ba83431b1d00ae010800f00062b2c001801f171e146418084f300062df45739245004e033c03483270f6e064c5b88b650aca46445c3843b057d00860018b98803b123c2f14015970e172c5a4400d8ef2047409482ef049a0412001c16100030054007800303ca) (ReplayFast.packedGroup 6 0x105c004400d801a053c003400d853e000c006800500a60134003801b05360a94015804302ae00d4018848f00210036006829f000500360038001067e0a6c1528761248e055c012400b8e8630c43a0400982c600ba003c00915ce054c0034009800e0594013800716b2002c5cd801d159600245cb83e90442108c5c7869f0b0a2e1a004c00917320074565800b17361c1c5ac831d004e001c1528b4908662e3c0ec8b871eee198c006941916250036126826c80130074565800916b1002e01380070a5e002c5c7800d172e1d2c27c84c50d7e056ca1d8acb05ba342c00a8b9919622e1c2818463254e514c0be4015800e1d2ca1d82cf09f22c9c2978507007e47ac03a843b00c100360058b8f16b20c740138007003a2b2c29d8b990e8e491c01680148017001c5ac831d004e0074565800b172e14ec144839b17322d245c3874700d62c4c685809d07062dc2005c01d1596001c297802703821d2c5a48f831f4a1a7c5c3873f00760b3c593800b001a1c145cc40278082016c5cd8027172e0074565841116920a6c015405b800e05940ad8b5915960174003802b02ca2d6402d852f004e2e5c2838747061a15ec8f5868f0d1a14dc5938b8716920e445c78551087630b4030c0070e8e14bc0cb861b16e20b5c07f8b7c80bb00245cc405b800e016c0b28b5880b7001c015805d00b62e6202ec50703a9016e02d8006804f00ac00391e31732009c5ac805b82b60024565404196b2009e0b280068013010418e8009000e32c429d8b87172e009c5cd852f1a662d242c884170ff2102c5c740418a020c04015805b0f5a46440ce87ff0e3202340ff86630c1e2c4c9da915703e22c9a004c00700122e6c3a78b590082016e3fc907c8083001c0048b9b0e962e5c280874f16b20efc8c89171170e102c5c785250051002638a800700121d540138b87196200ac5ac8041162647bc0fb829880830c2429e85450fee0dbc5934027800e01040688b8e80131c9c5cc8501000e1d645cb805b170e01045c782871316009c004405b860232c48bb802b113e22ac14b941b169101660b08002805f055c018401b8002006a016c4630a0e1c34296802f0392129c276860704020b5c0af854d0b9e4a9a004c16500590006000800880af00045d7405580022182029c001152101460008e74809b000464c404b80023532024c0011cb5011e0008e64808b00046ee4043800239f2020c40b115e0ad434f8584805700ac59b401f88ba007c21a4039863e00e201fc5070ea2154201dc33b22f500de0008cf28067000470e80258002058c012814f182639d464c8001082e00ca01ac00102c6053c0128c991cea3a044c58033854a3772018c001182500b60008db6804b000401281631cf900960008025005a058c73f402d805600b40b1814f000246c4454877d20fa3262016c00102c6304a015c00102c636da014c31d0a020bcc83e838d007e1fda012c00102c60022011c531012d00860008032803f0e1c256401d82b6001a00dc0011cfd004e09482fb0e0a0934166813e801f00046c6400780022e4a002c0011d01000e70e8001800a001c029802900020af413240018002000c01340078006006a002c00100060aa45ac400180062cdc00180070002006c0028029097612dc5cc8b8700262d92002c007003600845cc800f00460014777815115cd0016003801b004200a428c800516b20c7c02c802c8027142427a80290a32004a00dc0051595001e0018007056e006a003c003003a014c0038029017a2d22003c0070002014c00e8023001e00a400f80310a161a0c012814101fa121a012cb3f13162b7200ec003054a006e00083b10051001e0008029097a2d6a000c003000e00740118001001e00a400f81e5004a08a442788ab003600ac19680351e5e00da015c029004a08a442788ab00360994015401b804a00a4114884f11564634007801f0002006c01a8de30ef200da00dc025005208a442d877d0035009601485190046003c0f2800500760104196802509e614fc42788ab1e5e09940a88ba6808300ec0148519000a0104279853f109e22ac132844880832fc405e8be0807700a428c800500022f8c60f84f30a7e213c42d918d0efa1de42c88bb2806b008c1e28305050a08a200ec29f003900960028ace803b009400e8007005208a41528035063e016201ac04516b9009600e8007054a00a428e8005004a0c7c1f4836d183900960028bf106862fba00ec007005200045d08343054a2e7a003c0070042009401a8023065a003c01481e5003a08a4023884f115609940a88ada803b3dc40148151003900d601080250052147400291070a7e213c4558265157e00ae2ad8b3e804b008414f82a502aa00a200ec005220e2b340b68ab48037000407c805a800f00140118001000e3ea400e801b0a3a14fc427885110b622ac3d6877d004a0be401483d31dbe099404685ef001e010c307854723be36fa012c005000e3ea400d851d0a7e21448c8884f1156007408b82650051007600280071f52006c28e853f10a21eb400e8edf05f200ac0fe80248057008c00781e5000a3ea428e853f10a20ccc18280471d9a05446474025800a001c7d4801b0a3a14fc42887ad003a3b7c8c88e1123620a9402e401d8036001c0028fa9004a001400e829f17d100760028293053e2fc200dc0070002))) (q (ReplayFast.packedGroup 4 0x114190801b05f6005c1598003029e013467f8048802f098c00681610575000600085cd001e0adc15882b90d7e00dc019823b00960c3c055820a800300040218009856e0ae401040018012053c0068045001e000436e8761056600dc0cd801b055200ac334800b009a012439a8737019e24242c1804f17aa43748948017039a06548814009801e003402281ad009a0074298804900a2033c00c80430012051c00182a900550066006804505620ae40158019006d00760d6800f0e7e0cc4001801d00860ae411f8036803b003c00d8003001a0114190801d1f96011a00ec00d008a0134001800925b60142008c00500360034022814f009a004415b82a9008600ac0ae8ec900610046002800300360bd40a7804d0a560034022832502e60d0402187f705720f2a005c01b001a01140b0814f02ae000c026805500620bd400a8011001600140fb80390a8e017c025808d0fee183c0508c6a8023000c0cc800d008a47c44da84b1055a1a7c227802a80170054298814f02ae015c018800d02c2000c02a804d0036000402280530676002c0248633002100560a7804d02c2000c006804500120142008c5290a020bd4382853120fa017c1c687f70ff2044c08c918d0022423c3d6878f18c2032401e80b1238900461f383c107f247b400f882c8013) (q (ReplayFast.packedGroup 3 0x8c40ee87a70026227c02891b10766010a001c00f0012012400a802b0036055c0188501001a011402191b1044a227c00287e9002e000c0a781070099005e00a802b0002003402282b3006e0b0434f86a701aa014200ac1570002002c15682a9000600dc018801b0042090406d804b0a920132000c059002a00ac0068045029e013419180010086006c0ab853b006100560068045029e013419180010086006c15480031f960aa40018263029e01340248529003600a40174001856200ac00d82b700060004008815700620094658943d008e118c011401180220052000c0e9001e000400b802b055a0aa40104017801a) (ReplayFast.packedGroup 1 0x702c6001c0068045002a00ac126801b02ae00c418081270002002c38288a5008e000c06d823300220134062833b0646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39340 : (runProg 6 (evenMask 217) (s39340,get4 s39340 0) p39340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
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
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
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
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z6574 u108 108),(R u1 Z3 1)⟩,⟨Z1114,Z4529,Z1114,Z1114⟩,⟨Z1948,Z5163,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z5725 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3824,(R Z6688 u64 64),(R u1 Z206 1)⟩,⟨Z1376,(R (R Z4680 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2159,(R Z5286 u103 103),Z2159,Z2159⟩,⟨Z2983,(R (R Z5865 u56 56) u120 120),Z2983,Z2983⟩⟩,⟨⟨Z465,(R Z4042 u8 8),Z7493,Z465⟩,⟨(R u29 Z1510 29),(R Z4796 u8 8),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R (R Z5427 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3099 u108 108),Z6084,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z907,Z4331,Z907,Z907⟩,⟨Z1761,(R (R Z4881 u8 8) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z5566,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R Z6286 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3680,(R Z6604 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z1155 24),Z4556,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1978,Z5193,Z1978,Z1978⟩,⟨Z2778,(R (R Z5747 u56 56) u120 120),Z2778,Z2778⟩⟩,⟨⟨Z281,Z3874,(R (R (R Z6757 u68 68) u74 74) u108 108),Z281⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z4712 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2210,(R (R Z5309 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3004,(R (R Z5966 u68 68) u75 75),Z3004,Z3004⟩⟩,⟨⟨(R Z534 u12 12),Z4170,(R Z7590 u108 108),(R Z534 u12 12)⟩,⟨(R u29 Z1564 29),(R Z4816 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z5463,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3207,Z6134,Z3207,Z3207⟩⟩,⟨⟨Z959,Z4377,Z959,Z959⟩,⟨Z1815,(R Z4903 u8 8),Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z5602,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,Z6386,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z6636 u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1212 24),Z4596,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2035,Z5225,Z2035,Z2035⟩,⟨Z2831,Z5787,Z2831,Z2831⟩⟩,⟨⟨Z298,(R Z3982 u8 8),(R Z6857 u68 68),Z298⟩,⟨(R u29 Z1472 29),(R Z4757 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2254,Z5334,Z2254,Z2254⟩,⟨Z3032,(R Z6006 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R Z746 u16 16),Z4211,(R Z7750 u108 108),(R Z746 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4839 u8 8),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5485 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,(R Z6184 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z992,Z4426,Z992,Z992⟩,⟨Z1832,Z5090,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z5657,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z6428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,Z6664,(R u1 Z102 1)⟩,⟨Z1304,(R Z4643 u103 103),Z1304,Z1304⟩,⟨Z2107,Z5253,Z2107,Z2107⟩,⟨Z2942,Z5840,Z2942,Z2942⟩⟩,⟨⟨Z347,(R (R Z4020 u8 8) u103 103),(R Z7130 u108 108),Z347⟩,⟨(R u93 Z1493 93),(R Z4775 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z5382 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3055,(R Z6036 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4260,(R Z7798 u108 108),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1733,(R (R Z4860 u8 8) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2502 49),(R (R Z5528 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3316 u120 120),(R Z6226 u74 74),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u29 Z1051 29),Z4486,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5136,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2650 u56 56),(R (R Z5703 u56 56) u120 120),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3550,(R Z6544 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z6582,(R u1 Z7 1)⟩,⟨Z1139,(R (R Z4537 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1963,Z5175,Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z5731 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z6696,(R u65 Z233 65)⟩,⟨(R Z1383 u28 28),Z4687,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5292,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2988,(R Z5874 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z478,Z4136,Z7531,Z478⟩,⟨(R u93 Z1531 93),(R Z4802 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z5439 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6092,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z922,(R Z4340 u103 103),Z922,Z922⟩,⟨Z1770,(R Z4886 u8 8),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z5573 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z6352,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z6612,(R u65 Z28 65)⟩,⟨Z1167,Z4566,Z1167,Z1167⟩,⟨Z1989,(R (R Z5204 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2782 u120 120),Z5751,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z286,Z3879,(R Z6839 u68 68),Z286⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z4718 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2232,Z5315,Z2232,Z2232⟩,⟨Z3011,(R Z5978 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4176 u56 56) u120 120),Z7620,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z4823 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2397 45),(R (R Z5469 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3233 u64 64),(R Z6142 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z968,Z4388,Z968,Z968⟩,⟨Z1820,Z5062,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z5607,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3430,(R Z6398 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R Z6643 u108 108),(R u65 Z67 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4604,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2067,Z5235,Z2067,Z2067⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5803 u56 56) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z315,(R Z3994 u8 8),(R (R Z6866 u68 68) u108 108),Z315⟩,⟨(R u29 Z1477 29),(R Z4761 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R (R Z5359 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,(R Z6014 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z758 80),Z4228,Z7761,(R u80 Z758 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u80 Z2471 80),(R (R Z5495 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3294,(R Z6200 u74 74),Z3294,Z3294⟩⟩,⟨⟨Z999,(R Z4440 u103 103),Z999,Z999⟩,⟨Z1836,(R Z5094 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z5662,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,Z6436,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R Z6671 u64 64),(R u65 Z127 65)⟩,⟨Z1324,Z4656,Z1324,Z1324⟩,⟨(R u109 Z2121 109),Z5257,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,(R (R Z5847 u56 56) u120 120),Z2959,Z2959⟩⟩,⟨⟨(R Z351 u103 103),(R Z4026 u8 8),(R Z7207 u74 74),(R Z351 u103 103)⟩,⟨(R u93 Z1497 93),(R Z4781 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6050,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4284 u103 103),(R (R Z7802 u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R Z4866 u8 8),Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z5538 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R Z6254 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4498 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1886 45),Z5141,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2654 u56 56),Z5711,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3572,Z6552,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z6590,(R u1 Z12 1)⟩,⟨(R Z1143 u88 88),Z4542,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5180,Z1968,Z1968⟩,⟨Z2742,Z5736,Z2742,Z2742⟩⟩,⟨⟨Z256,Z3855,Z6704,Z256⟩,⟨Z1401,(R (R Z4693 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2191,Z5297,Z2191,Z2191⟩,⟨Z2992,Z5935,Z2992,Z2992⟩⟩,⟨⟨(R Z485 u12 12),Z4146,Z7542,(R Z485 u12 12)⟩,⟨(R u93 Z1535 93),(R Z4806 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R (R Z5450 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6102 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,Z4348,Z931,Z931⟩,⟨Z1788,(R Z4891 u8 8),Z1788,Z1788⟩,⟨(R u49 Z2529 49),(R (R Z5582 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,Z6368,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z6622,(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),Z4578,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1995,Z5212,Z1995,Z1995⟩,⟨(R Z2786 u120 120),Z5768,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z290,Z3883,(R Z6846 u68 68),Z290⟩,⟨(R u92 (R u76 Z1455 76) 92),Z4727,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5319 u103 103),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3020,(R Z5994 u68 68),Z3020,Z3020⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4184,Z7733,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z4829 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z5474,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,Z6154,Z3243,Z3243⟩⟩,⟨⟨Z980,(R (R Z4405 u56 56) u120 120),Z980,Z980⟩,⟨Z1824,(R (R Z5069 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z5622,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z6412,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z6650 u64 64) u108 108),Z88⟩,⟨(R u29 Z1261 29),Z4614,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5241,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4002 u8 8),Z6956,(R Z321 u8 8)⟩,⟨(R u93 Z1485 93),(R Z4767 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5371,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,(R Z6022 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4238 u56 56) u120 120),(R Z7769 u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4849 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u108 108),(R (R Z5504 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3302,(R (R Z6208 u74 74) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u24 Z1008 24),Z4452,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1845,Z5099,Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R Z5682 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3503,Z6444,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3806,Z6678,(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1330 u28 28),Z4663,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2145,(R (R Z5264 u56 56) u120 120),Z2145,Z2145⟩,⟨Z2968,Z5851,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z388 80),(R Z4032 u8 8),(R Z7285 u74 74),(R u80 Z388 80)⟩,⟨(R u29 Z1502 29),(R Z4785 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5405,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u92 Z3082 92),Z6068,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4299 u56 56) u120 120),(R Z7825 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R (R Z5547 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z6262 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z1095,Z4511,Z1095,Z1095⟩,⟨Z1924,Z5146,Z1924,Z1924⟩,⟨Z2674,Z5716,Z2674,Z2674⟩,⟨Z3595,Z6560,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z6598 u64 64),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z4550,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,(R (R Z5188 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2768,Z5741,Z2768,Z2768⟩⟩,⟨⟨(R Z268 u8 8),Z3864,(R Z6710 u64 64),(R Z268 u8 8)⟩,⟨(R u92 Z1441 92),Z4698,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2204,(R (R Z5303 u56 56) u120 120),Z2204,Z2204⟩,⟨Z2996,(R Z5958 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z529,Z4162,(R (R Z7551 u64 64) u108 108),Z529⟩,⟨(R u29 Z1554 29),(R Z4812 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z5457,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z6118,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,Z4358,Z936,Z936⟩,⟨Z1811,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2549 113),Z5587,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,Z6378,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z6628 u64 64),(R u1 Z38 1)⟩,⟨Z1200,Z4584,Z1200,Z1200⟩,⟨Z2001,(R (R Z5218 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2807,Z5778,Z2807,Z2807⟩⟩,⟨⟨Z294,Z3922,(R Z6850 u68 68),Z294⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z4753 u8 8),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨Z2245,Z5326,Z2245,Z2245⟩,⟨Z3028,(R (R Z6001 u68 68) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z722 u74 74),Z4202,(R Z7741 u108 108),(R Z722 u74 74)⟩,⟨(R u93 Z1593 93),(R Z4835 u8 8),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z5478,Z2435,Z2435⟩,⟨Z3254,(R Z6166 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z986,Z4410,Z986,Z986⟩,⟨Z1828,Z5079,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z5646,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3463,Z6420,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z6656,(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z4628 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5246,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z332,(R Z4012 u8 8),Z7029,Z332⟩,⟨(R u93 Z1489 93),(R Z4771 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z5376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,(R (R Z6028 u64 64) u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4244,(R (R Z7781 u64 64) u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z5522,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3312 u120 120),(R Z6216 u74 74),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u92 Z1030 92),Z4467,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1865 u108 108),(R (R Z5123 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,Z5691,Z2626,Z2626⟩,⟨Z3521,Z6536,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3817,Z6683,(R (R Z167 u8 8) u12 12)⟩,⟨(R u92 Z1344 92),Z4671,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2152,(R (R Z5273 u56 56) u120 120),Z2152,Z2152⟩,⟨Z2976,(R (R Z5858 u56 56) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4036 u8 8) u56 56) u120 120),(R (R Z7376 u64 64) u75 75),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R (R Z4791 u8 8) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R (R Z5414 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3089,(R Z6076 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z883,Z4318,Z7844,Z883⟩,⟨Z1756,(R (R Z4876 u8 8) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z5559 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R Z6272 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1105,(R Z4523 u103 103),Z1105,Z1105⟩,⟨Z1940,(R (R Z5153 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2678,(R (R Z5721 u56 56) u120 120),Z2678,Z2678⟩,⟨Z3615,(R Z6567 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z6576 u108 108),(R u1 Z4 1)⟩,⟨Z1127,Z4530,Z1127,Z1127⟩,⟨Z1956,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1956,Z1956⟩,⟨Z2705,(R Z5726 u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z221 65),Z3825,Z6690,(R u65 Z221 65)⟩,⟨Z1380,Z4683,Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2984,(R (R Z5869 u56 56) u120 120),Z2984,Z2984⟩⟩,⟨⟨Z466,(R Z4047 u8 8),Z7498,Z466⟩,⟨(R u93 Z1527 93),(R Z4797 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z5432,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,Z6086,Z3105,Z3105⟩⟩,⟨⟨Z908,Z4334,Z908,Z908⟩,⟨Z1762,(R (R Z4882 u8 8) u103 103),Z1762,Z1762⟩,⟨Z2522,Z5567,Z2522,Z2522⟩,⟨Z3352,(R (R Z6290 u64 64) u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,Z6606,(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),(R Z4560 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,Z5194,Z1983,Z1983⟩,⟨Z2779,(R (R Z5748 u56 56) u120 120),Z2779,Z2779⟩⟩,⟨⟨Z282,Z3875,(R Z6798 u68 68),Z282⟩,⟨(R u92 Z1448 92),(R (R Z4714 u56 56) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2211,Z5310,Z2211,Z2211⟩,⟨Z3005,(R (R Z5968 u68 68) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),Z4172,Z7599,(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z4818 u8 8) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z5464,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,Z6136,Z3208,Z3208⟩⟩,⟨⟨Z960,Z4381,Z960,Z960⟩,⟨(R Z1817 u103 103),Z5057,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z5604 u56 56) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3422,Z6390,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z6638 u108 108),(R u1 Z43 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4598,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2041,Z5230,Z2041,Z2041⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z5792 u56 56) u103 103) u120 120),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z299,(R Z3983 u8 8),(R (R Z6862 u64 64) u68 68),Z299⟩,⟨(R u29 Z1473 29),(R Z4758 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2259,(R (R Z5336 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3033,(R Z6008 u68 68),Z3033,Z3033⟩⟩,⟨⟨(R Z747 u16 16),Z4216,(R Z7752 u108 108),(R Z747 u16 16)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z4840 u8 8),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5488,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z6194 u74 74),Z3263,Z3263⟩⟩,⟨⟨Z993,Z4427,Z993,Z993⟩,⟨Z1833,Z5091,Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z5659 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,Z6430,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,Z6666,(R u1 Z103 1)⟩,⟨Z1307,(R Z4648 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z5254 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z5842,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u103 103),(R Z4022 u8 8),(R Z7136 u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1494 93),(R (R Z4776 u8 8) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z5383,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3060,(R Z6038 u75 75),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4261,(R Z7799 u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1734,(R Z4861 u8 8),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z5532,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z6232 u64 64) u74 74),Z3317,Z3317⟩⟩,⟨⟨Z1065,Z4487,Z1065,Z1065⟩,⟨(R (R Z1870 u68 68) u108 108),Z5137,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2651 u56 56),Z5707,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3551,Z6546,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z6584,(R u1 Z8 1)⟩,⟨Z1140,(R (R Z4538 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1964,Z5176,Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z5732,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3850,(R Z6698 u64 64),Z244⟩,⟨(R u92 Z1390 92),Z4688,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2187 u74 74),(R (R Z5294 u56 56) u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2989,(R Z5875 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z481 u12 12),Z4138,(R Z7539 u108 108),(R Z481 u12 12)⟩,⟨(R u93 Z1532 93),(R Z4803 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z5441,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6094,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z923,Z4342,Z923,Z923⟩,⟨Z1784,(R Z4887 u8 8),Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z5574,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z6362,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,Z6614,(R u65 Z29 65)⟩,⟨Z1190,Z4568,Z1190,Z1190⟩,⟨Z1990,Z5207,Z1990,Z1990⟩,⟨(R Z2783 u120 120),Z5752,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z287,Z3880,(R Z6840 u68 68),Z287⟩,⟨(R u92 Z1452 92),(R (R Z4719 u56 56) u120 120),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R Z2236 u108 108),Z5316,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,(R Z5980 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4178,(R Z7622 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z4826 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z5470,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),Z6146,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(R Z4392 u103 103),Z970,Z970⟩,⟨Z1821,Z5066,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z5608,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R Z6399 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R Z6644 u108 108),(R u65 Z68 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z4606 u56 56) u120 120),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2069,Z5238,Z2069,Z2069⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5807 u56 56) u120 120),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z317,(R Z3998 u8 8),(R (R (R Z6868 u64 64) u68 68) u108 108),Z317⟩,⟨(R u29 Z1479 29),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2302 45),Z5366,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R Z6016 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R Z776 u75 75),Z4230,(R Z7762 u64 64),(R Z776 u75 75)⟩,⟨Z1659,(R Z4846 u8 8),Z1659,Z1659⟩,⟨(R u80 Z2476 80),Z5496,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3296,(R Z6202 u74 74),Z3296,Z3296⟩⟩,⟨⟨(R u24 Z1001 24),Z4442,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z5095,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z5666,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z6438,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R Z6672 u64 64),(R u65 Z130 65)⟩,⟨Z1327,(R (R Z4657 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R (R Z5848 u56 56) u120 120),Z2962,Z2962⟩⟩,⟨⟨(R Z352 u103 103),(R Z4027 u8 8),(R (R Z7265 u74 74) u108 108),(R Z352 u103 103)⟩,⟨(R u93 Z1498 93),(R Z4782 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R (R Z5399 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6052,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4288,(R Z7807 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z4867 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z5540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z6256 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4500 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5142,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,(R (R Z5713 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3575,Z6554,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z6592,(R u1 Z16 1)⟩,⟨(R Z1144 u88 88),Z4543,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R Z5183 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2754,Z5737,Z2754,Z2754⟩⟩,⟨⟨Z264,Z3857,(R Z6706 u64 64),Z264⟩,⟨Z1404,(R (R Z4694 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2197,(R (R Z5299 u56 56) u120 120),Z2197,Z2197⟩,⟨Z2993,Z5939,Z2993,Z2993⟩⟩,⟨⟨Z524,Z4152,Z7543,Z524⟩,⟨(R u93 Z1536 93),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z5454,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6106 u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,(R (R Z4353 u56 56) u120 120),Z932,Z932⟩,⟨Z1789,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R (R Z5583 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3378,Z6370,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z6624,Z35⟩,⟨(R Z1197 u88 88),Z4579,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,Z5213,Z1996,Z1996⟩,⟨Z2787,(R (R Z5770 u56 56) u120 120),Z2787,Z2787⟩⟩,⟨⟨Z291,Z3885,(R (R Z6847 u64 64) u68 68),Z291⟩,⟨(R u92 (R u76 Z1456 76) 92),Z4728,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5321,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3021,(R Z5996 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z671,Z4188,(R Z7734 u108 108),Z671⟩,⟨(R u93 Z1590 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z5475,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3244,Z6156,Z3244,Z3244⟩⟩,⟨⟨Z981,(R (R Z4406 u56 56) u120 120),Z981,Z981⟩,⟨Z1825,Z5072,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3458,Z6414,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z6651 u64 64) u108 108),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),Z4615,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2078 u103 103),(R (R Z5243 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u49 Z2907 49),(R Z5817 u103 103),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4004 u8 8),(R Z7000 u64 64),(R Z323 u8 8)⟩,⟨(R u93 Z1486 93),(R Z4768 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5373,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,(R Z6024 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4239 u56 56) u120 120),Z7770,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4850 u8 8),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5505 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,(R Z6210 u74 74),Z3303,Z3303⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4454 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1847,Z5100,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z6446 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3811,Z6680,(R Z164 u8 8)⟩,⟨(R u92 Z1335 92),Z4664,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2146,Z5265,Z2146,Z2146⟩,⟨Z2970,Z5852,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z394 80),(R (R (R Z4033 u8 8) u56 56) u120 120),(R Z7312 u75 75),(R u80 Z394 80)⟩,⟨(R u29 Z1503 29),(R Z4787 u8 8),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R (R Z5408 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3083,Z6070,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4300 u56 56) u120 120),(R (R Z7831 u64 64) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R Z4873 u8 8),Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z5548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z6264 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1096 24),Z4512,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1934,Z5147,Z1934,Z1934⟩,⟨(R Z2675 u120 120),(R Z5717 u103 103),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3596,Z6562,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z6599 u64 64),(R u65 Z21 65)⟩,⟨Z1148,Z4551,Z1148,Z1148⟩,⟨Z1974,(R (R Z5189 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2769,Z5742,Z2769,Z2769⟩⟩,⟨⟨(R Z270 u8 8),Z3866,(R Z6711 u64 64),(R Z270 u8 8)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z4702,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2205,Z5306,Z2205,Z2205⟩,⟨Z2997,(R Z5960 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z530,Z4164,(R Z7556 u64 64),Z530⟩,⟨(R u29 Z1555 29),(R Z4813 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z5458,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3195,Z6120,Z3195,Z3195⟩⟩,⟨⟨Z941,Z4360,Z941,Z941⟩,⟨(R Z1812 u103 103),(R (R (R Z4900 u8 8) u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z5594 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3390,Z6380,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z6630 u108 108),(R u1 Z39 1)⟩,⟨(R u24 Z1202 24),Z4586,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2030,Z5219,Z2030,Z2030⟩,⟨(R Z2809 u56 56),(R (R Z5783 u56 56) u120 120),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z295,Z3946,(R Z6851 u68 68),Z295⟩,⟨(R u92 Z1461 92),(R Z4754 u8 8),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨Z2247,Z5327,Z2247,Z2247⟩,⟨Z3029,(R (R Z6002 u68 68) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z724,Z4204,Z7742,Z724⟩,⟨(R u93 Z1594 93),(R Z4836 u8 8),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),Z5480,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,(R Z6178 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z988,Z4412,Z988,Z988⟩,⟨Z1829,(R (R Z5084 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3464,(R Z6422 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z6658,(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u120 120),Z5249,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2933 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z334,(R Z4014 u8 8),Z7087,Z334⟩,⟨(R u93 Z1490 93),(R Z4772 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z5378 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z6030,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4252,(R Z7786 u64 64),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4856 u8 8),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z5524 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3313,(R Z6218 u74 74),Z3313,Z3313⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4468,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5127,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2628,(R (R Z5694 u56 56) u120 120),Z2628,Z2628⟩,⟨Z3545,Z6538,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3818,Z6684,Z194⟩,⟨(R u92 Z1348 92),Z4672,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2153,(R (R Z5281 u56 56) u120 120),Z2153,Z2153⟩,⟨Z2978,Z5861,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4038 u8 8),(R (R Z7381 u75 75) u108 108),(R u1 Z415 1)⟩,⟨(R u29 Z1507 29),(R Z4792 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z5421,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u92 Z3091 92),Z6078,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z894,Z4326,Z7846,Z894⟩,⟨Z1758,(R (R Z4877 u8 8) u103 103),Z1758,Z1758⟩,⟨(R u113 Z2517 113),(R Z5560 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z6274 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1107 24),Z4526,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,Z5158,Z1943,Z1943⟩,⟨(R Z2679 u120 120),Z5722,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3616,(R Z6568 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6578,(R u1 Z5 1)⟩,⟨Z1131,Z4531,Z1131,Z1131⟩,⟨Z1957,Z5172,Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z6692,(R u65 Z227 65)⟩,⟨(R Z1381 u28 28),Z4684,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5289 u103 103),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2985,(R (R Z5870 u56 56) u120 120),Z2985,Z2985⟩⟩,⟨⟨Z476,Z4122,(R Z7500 u64 64),Z476⟩,⟨(R u93 Z1528 93),(R Z4798 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6088,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z920,Z4336,Z920,Z920⟩,⟨Z1763,(R Z4883 u8 8),Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R (R Z5568 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R (R Z6292 u64 64) u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z6608,(R u65 Z26 65)⟩,⟨Z1161,Z4563,Z1161,Z1161⟩,⟨Z1984,Z5197,Z1984,Z1984⟩,⟨Z2780,(R (R Z5749 u56 56) u120 120),Z2780,Z2780⟩⟩,⟨⟨Z283,Z3876,(R (R Z6805 u64 64) u68 68),Z283⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z4715 u56 56) u120 120),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2212,Z5312,Z2212,Z2212⟩,⟨Z3006,(R Z5974 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z618,(R (R Z4174 u56 56) u120 120),(R Z7605 u108 108),Z618⟩,⟨(R u29 Z1566 29),(R Z4819 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z5466,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6138,Z3209,Z3209⟩⟩,⟨⟨Z962,Z4382,Z962,Z962⟩,⟨Z1818,Z5058,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z5605,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3424,Z6394,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z6640 u108 108),(R u1 Z44 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4600,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5231 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2835 u120 120),(R Z5793 u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z300,(R Z3986 u8 8),(R (R Z6863 u68 68) u108 108),Z300⟩,⟨(R u29 Z1475 29),(R Z4759 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u12 12),Z5343,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3035,(R Z6010 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R Z748 u16 16),(R Z4224 u103 103),(R (R Z7753 u64 64) u108 108),(R Z748 u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z4841 u8 8) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5490 u56 56) u120 120),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3291,(R Z6196 u74 74),Z3291,Z3291⟩⟩,⟨⟨(R u24 Z995 24),Z4428,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5092,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z5660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,Z6432,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z6668,(R u1 Z104 1)⟩,⟨Z1315,Z4652,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z5255,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2947,(R (R Z5843 u56 56) u120 120),Z2947,Z2947⟩⟩,⟨⟨(R Z349 u103 103),(R Z4023 u8 8),Z7165,(R Z349 u103 103)⟩,⟨(R u93 Z1495 93),(R Z4777 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z5386 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3066,Z6046,Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4265,(R Z7800 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1735,(R (R (R Z4864 u8 8) u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5535,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R Z6238 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1070 93),Z4492,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5138,Z1871,Z1871⟩,⟨Z2652,Z5708,Z2652,Z2652⟩,⟨Z3564,Z6548,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z6586,(R u1 Z9 1)⟩,⟨Z1141,(R (R Z4539 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1966,Z5177,Z1966,Z1966⟩,⟨Z2731,(R (R Z5734 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z247,Z3852,(R Z6700 u64 64),Z247⟩,⟨(R u92 Z1393 92),Z4691,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5295,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2990,Z5899,Z2990,Z2990⟩⟩,⟨⟨(R Z482 u12 12),Z4142,Z7540,(R Z482 u12 12)⟩,⟨(R u93 Z1533 93),(R Z4804 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z5443,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6096,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,Z4343,Z926,Z926⟩,⟨Z1786,(R Z4888 u8 8),Z1786,Z1786⟩,⟨(R u49 Z2527 49),(R (R Z5577 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,Z6364,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z6616,(R u65 Z30 65)⟩,⟨Z1193,(R (R Z4573 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1993,Z5208,Z1993,Z1993⟩,⟨(R Z2784 u120 120),(R (R Z5757 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z288,Z3881,(R (R Z6841 u68 68) u108 108),Z288⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z4720 u56 56) u120 120),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5317,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3017,(R Z5990 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4180,Z7625,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R Z4827 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z5472,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z6148,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z972,Z4395,Z972,Z972⟩,⟨Z1822,Z5067,Z1822,Z1822⟩,⟨Z2574,(R (R Z5613 u56 56) u120 120),Z2574,Z2574⟩,⟨Z3452,(R Z6400 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z6646 u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R (R Z4608 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,(R Z5239 u103 103),Z2071,Z2071⟩,⟨(R Z2839 u103 103),(R (R Z5811 u56 56) u120 120),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z318,(R Z4000 u8 8),(R (R Z6873 u64 64) u68 68),Z318⟩,⟨(R u29 Z1483 29),(R Z4765 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),(R (R Z5369 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3043,(R Z6018 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4232,(R Z7765 u64 64),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4847 u8 8),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2477 80),(R (R Z5499 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3297,(R Z6204 u74 74),Z3297,Z3297⟩⟩,⟨⟨(R u24 Z1002 24),Z4448,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z5096,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R (R Z5668 u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,Z6440,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3799,Z6674,(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1328 u28 28),(R (R Z4659 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2136,(R Z5260 u103 103),Z2136,Z2136⟩,⟨Z2965,(R (R Z5849 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z381 80),(R Z4028 u8 8),(R (R Z7271 u64 64) u74 74),(R u80 Z381 80)⟩,⟨(R u93 Z1499 93),(R Z4783 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z5400,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3079,Z6062,Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4297 u56 56) u120 120),Z7810,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,(R (R Z4868 u8 8) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z5541,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z6258 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1083 93),Z4502,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z5144 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,Z5714,Z2664,Z2664⟩,⟨Z3589,Z6556,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z6594,(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4547,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z5186,Z1971,Z1971⟩,⟨(R Z2756 u56 56),(R (R Z5739 u56 56) u120 120),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z265,Z3860,(R Z6707 u64 64),Z265⟩,⟨(R Z1412 u75 75),(R (R Z4695 u56 56) u120 120),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2198,Z5300,Z2198,Z2198⟩,⟨Z2994,(R Z5954 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z525,Z4156,Z7544,Z525⟩,⟨Z1552,(R Z4810 u8 8),Z1552,Z1552⟩,⟨Z2381,Z5455,Z2381,Z2381⟩,⟨Z3158,Z6114,Z3158,Z3158⟩⟩,⟨⟨Z933,(R (R Z4354 u56 56) u120 120),Z933,Z933⟩,⟨Z1799,(R Z4895 u8 8),Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z5584,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,Z6372,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z6626 u64 64),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z4580,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,(R Z5214 u103 103),Z1998,Z1998⟩,⟨Z2801,(R (R Z5775 u56 56) u120 120),Z2801,Z2801⟩⟩,⟨⟨Z292,Z3886,(R Z6848 u68 68),Z292⟩,⟨(R u92 Z1457 92),(R Z4751 u8 8),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R Z2241 u75 75),(R (R Z5323 u56 56) u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3023,(R Z5998 u68 68),Z3023,Z3023⟩⟩,⟨⟨(R Z694 u16 16),Z4194,Z7735,(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R Z4831 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z5476,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3245,Z6158,Z3245,Z3245⟩⟩,⟨⟨Z984,(R (R Z4407 u56 56) u120 120),Z984,Z984⟩,⟨Z1826,Z5073,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z5634 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,Z6416,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z6652 u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z4620,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5244,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z326,(R Z4006 u8 8),(R Z7009 u108 108),Z326⟩,⟨(R u93 Z1487 93),(R Z4769 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z5374 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,(R (R Z6026 u64 64) u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4240 u56 56) u120 120),(R Z7775 u64 64),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4851 u8 8) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5506,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3309,(R Z6212 u74 74),Z3309,Z3309⟩⟩,⟨⟨Z1019,Z4462,Z1019,Z1019⟩,⟨Z1850,Z5105,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z5689 u56 56) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z6448 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3813,Z6681,(R Z165 u12 12)⟩,⟨(R u92 Z1337 92),Z4666,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2150,Z5266,Z2150,Z2150⟩,⟨Z2973,(R (R Z5853 u56 56) u120 120),Z2973,Z2973⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z4034 u8 8) u56 56) u120 120),(R (R Z7355 u75 75) u108 108),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1504 29),(R Z4788 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R (R Z5412 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u92 Z3085 92),Z6072,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R (R Z7832 u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R Z4874 u8 8),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z5552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R (R Z6268 u75 75) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1098 24),Z4519,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1936,Z5148,Z1936,Z1936⟩,⟨(R Z2676 u120 120),Z5718,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3613,Z6564,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z6600 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1149 24),Z4553,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,Z5190,Z1975,Z1975⟩,⟨Z2770,(R (R Z5743 u56 56) u120 120),Z2770,Z2770⟩⟩,⟨⟨Z276,Z3868,(R Z6712 u64 64),Z276⟩,⟨(R u92 Z1443 92),(R (R Z4709 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2206,(R (R Z5307 u56 56) u120 120),Z2206,Z2206⟩,⟨Z2998,(R (R Z5962 u68 68) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z531,Z4166,Z7559,Z531⟩,⟨(R u29 Z1556 29),(R Z4814 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R (R Z5460 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3205,Z6130,Z3205,Z3205⟩⟩,⟨⟨Z957,Z4362,Z957,Z957⟩,⟨(R Z1813 u103 103),(R Z4901 u8 8),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),Z5599,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,Z6382,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R Z6632 u108 108),(R u1 Z40 1)⟩,⟨(R u24 Z1203 24),Z4587,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2031,Z5220,Z2031,Z2031⟩,⟨(R Z2810 u56 56),(R (R Z5784 u56 56) u120 120),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z296,(R (R Z3958 u56 56) u120 120),(R (R Z6855 u64 64) u68 68),Z296⟩,⟨(R u29 Z1469 29),(R Z4755 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2248,Z5330,Z2248,Z2248⟩,⟨Z3030,(R (R Z6003 u68 68) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z741,Z4206,(R Z7747 u64 64),Z741⟩,⟨(R u93 Z1595 93),(R Z4837 u8 8),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),(R Z5482 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3259,(R Z6180 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z989,Z4414,Z989,Z989⟩,⟨Z1830,Z5086,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z6424 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z6660,(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5250 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,(R Z4015 u8 8),Z7104,Z340⟩,⟨(R u93 Z1491 93),(R Z4773 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z5379,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z6032,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z817 80),Z4254,Z7789,(R u80 Z817 80)⟩,⟨Z1712,(R Z4857 u8 8),Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z5526,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3314 u120 120),(R Z6222 u74 74),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1042,Z4469,Z1042,Z1042⟩,⟨(R Z1867 u68 68),Z5131,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,(R (R Z5698 u56 56) u120 120),Z2648,Z2648⟩,⟨Z3546,Z6540,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3821,(R Z6686 u64 64),(R u1 Z195 1)⟩,⟨(R Z1358 u74 74),Z4674,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2156,Z5283,Z2156,Z2156⟩,⟨Z2979,(R (R Z5863 u56 56) u120 120),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z452 65),(R Z4039 u8 8),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u65 Z452 65)⟩,⟨(R u29 Z1508 29),(R Z4793 u8 8),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5422,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3093 92),Z6080,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z904,Z4328,(R Z7848 u64 64),Z904⟩,⟨Z1759,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z5561 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z6278 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1108 24),Z4527,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,(R (R Z5161 u56 56) u120 120),Z1945,Z1945⟩,⟨(R Z2680 u120 120),Z5723,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3618,Z6570,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z6580,(R u1 Z6 1)⟩,⟨Z1138,Z4534,Z1138,Z1138⟩,⟨Z1962,(R (R Z5174 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z5730 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,Z6694,(R u65 Z232 65)⟩,⟨(R Z1382 u28 28),Z4686,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5290 u103 103),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2986,(R (R Z5871 u56 56) u120 120),Z2986,Z2986⟩⟩,⟨⟨Z477,Z4130,Z7523,Z477⟩,⟨(R u93 Z1530 93),(R Z4801 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z5436,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6090,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z921,(R Z4338 u103 103),Z921,Z921⟩,⟨Z1765,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z5572,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,Z6350,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z6610,(R u65 Z27 65)⟩,⟨Z1164,Z4564,Z1164,Z1164⟩,⟨Z1987,Z5199,Z1987,Z1987⟩,⟨(R Z2781 u120 120),Z5750,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z285,Z3878,(R (R Z6817 u64 64) u68 68),Z285⟩,⟨(R u92 Z1450 92),(R (R Z4716 u56 56) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2229,Z5313,Z2229,Z2229⟩,⟨Z3009,(R Z5976 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4175 u56 56) u120 120),(R (R Z7617 u64 64) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2396 45),Z5467,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,Z6140,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4383,Z967,Z967⟩,⟨Z1819,Z5061,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z5606,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,Z6396,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z6642 u108 108),(R u1 Z45 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4602,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5234,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5798 u56 56) u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z314,(R Z3990 u8 8),(R (R Z6865 u68 68) u108 108),Z314⟩,⟨(R u29 Z1476 29),(R (R Z4760 u8 8) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5352,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z6012 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z750,Z4226,(R Z7758 u64 64),Z750⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z4842 u8 8),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u80 Z2470 80),Z5491,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3293,(R Z6198 u74 74),Z3293,Z3293⟩⟩,⟨⟨(R u24 Z996 24),Z4432,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1835,Z5093,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z5661,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,Z6434,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R Z6670 u64 64),(R u65 Z126 65)⟩,⟨Z1317,Z4654,Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z5256,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2958,Z5846,Z2958,Z2958⟩⟩,⟨⟨(R Z350 u103 103),(R Z4024 u8 8),(R Z7169 u64 64),(R Z350 u103 103)⟩,⟨(R u93 Z1496 93),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R Z5391 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6048,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z827 80),Z4276,(R Z7801 u108 108),(R u80 Z827 80)⟩,⟨Z1736,(R Z4865 u8 8),Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z5536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R Z6242 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z5140 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2653 u56 56),(R Z5709 u103 103),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3566,Z6550,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z6588,(R u1 Z11 1)⟩,⟨(R Z1142 u88 88),(R (R Z4540 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R (R Z5179 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2734,Z5735,Z2734,Z2734⟩⟩,⟨⟨Z255,Z3854,Z6702,Z255⟩,⟨(R u92 Z1395 92),Z4692,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2189,Z5296,Z2189,Z2189⟩,⟨Z2991,Z5919,Z2991,Z2991⟩⟩,⟨⟨(R Z483 u12 12),Z4144,Z7541,(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),(R (R Z4805 u8 8) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R Z5446 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6098 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4346,Z927,Z927⟩,⟨Z1787,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2528 49),(R (R Z5581 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,Z6366,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z6620,(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),(R (R Z4576 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1994,Z5210,Z1994,Z1994⟩,⟨Z2785,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2785,Z2785⟩⟩,⟨⟨Z289,Z3882,(R Z6842 u68 68),Z289⟩,⟨(R u92 Z1454 92),Z4724,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5318,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3018,(R Z5992 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4182,(R Z7629 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),(R Z4828 u8 8),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),(R Z5473 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,Z6150,Z3242,Z3242⟩⟩,⟨⟨Z979,Z4401,Z979,Z979⟩,⟨Z1823,Z5068,Z1823,Z1823⟩,⟨Z2575,(R (R Z5621 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3454,Z6410,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3758,(R Z6648 u108 108),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 Z1260 29),Z4612,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2074,Z5240,Z2074,Z2074⟩,⟨(R u49 Z2895 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z320,(R Z4001 u8 8),(R Z6876 u68 68),Z320⟩,⟨(R u93 Z1484 93),(R Z4766 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z5370,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,(R Z6020 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4234,(R Z7768 u64 64),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4848 u8 8),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2481 80),(R (R Z5503 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3300,(R (R Z6206 u74 74) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z1005,Z4450,Z1005,Z1005⟩,⟨Z1839,(R (R Z5098 u56 56) u120 120),Z1839,Z1839⟩,⟨(R u113 Z2613 113),(R (R Z5676 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3501,Z6442,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3800,Z6676,(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1329 u28 28),(R (R Z4660 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2144,Z5262,Z2144,Z2144⟩,⟨Z2967,Z5850,Z2967,Z2967⟩⟩,⟨⟨Z383,(R Z4030 u8 8),(R (R (R Z7277 u64 64) u74 74) u108 108),Z383⟩,⟨(R u29 Z1501 29),(R Z4784 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R (R Z5404 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z6066,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4298 u56 56) u120 120),(R Z7811 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R Z4869 u8 8),Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z5543 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,(R Z6260 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z1091,Z4504,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5145,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2670,Z5715,Z2670,Z2670⟩,⟨Z3591,Z6558,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z6596,(R u65 Z19 65)⟩,⟨Z1146,Z4549,Z1146,Z1146⟩,⟨Z1972,(R (R Z5187 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2757 u56 56),Z5740,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z267,Z3861,(R Z6708 u64 64),Z267⟩,⟨(R u92 Z1440 92),(R (R Z4696 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2199,Z5301,Z2199,Z2199⟩,⟨Z2995,(R Z5956 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z528,(R Z4160 u103 103),(R Z7545 u64 64),Z528⟩,⟨Z1553,(R Z4811 u8 8),Z1553,Z1553⟩,⟨Z2382,(R Z5456 u103 103),Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z6116,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4356 u56 56) u120 120),Z934,Z934⟩,⟨Z1800,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z5585,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3384,(R Z6374 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z6627 u64 64),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z4583,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,Z5216,Z1999,Z1999⟩,⟨Z2803,Z5776,Z2803,Z2803⟩⟩,⟨⟨Z293,Z3914,(R (R Z6849 u68 68) u108 108),Z293⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z4752 u8 8),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2243,Z5325,Z2243,Z2243⟩,⟨Z3026,(R Z6000 u68 68),Z3026,Z3026⟩⟩,⟨⟨(R Z695 u16 16),Z4196,(R Z7740 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2433 u103 103),(R (R Z5477 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3246,Z6162,Z3246,Z3246⟩⟩,⟨⟨Z985,(R (R Z4408 u56 56) u120 120),Z985,Z985⟩,⟨Z1827,Z5074,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z5643 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,Z6418,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z6654,(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z4624 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5245,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R Z5823 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z329,(R Z4009 u8 8),Z7011,Z329⟩,⟨(R u93 Z1488 93),(R Z4770 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z5375,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,(R (R Z6027 u64 64) u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4242,(R Z7776 u108 108),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4852 u8 8),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5517 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3311 u120 120),(R Z6214 u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u92 Z1024 92),Z4463,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1856,(R (R Z5111 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z5690,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3517,Z6534,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3816,Z6682,(R (R Z166 u8 8) u12 12)⟩,⟨Z1342,Z4668,Z1342,Z1342⟩,⟨Z2151,Z5267,Z2151,Z2151⟩,⟨Z2975,(R (R Z5857 u56 56) u120 120),Z2975,Z2975⟩⟩,⟨⟨Z406,(R (R (R Z4035 u8 8) u56 56) u120 120),(R (R Z7370 u75 75) u108 108),Z406⟩,⟨(R u29 Z1505 29),(R Z4789 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z5413 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3087 92),(R Z6074 u108 108),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z4875 u8 8),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z5555 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R Z6270 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4521 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1937,Z5150,Z1937,Z1937⟩,⟨(R Z2677 u120 120),Z5719,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3614,(R Z6566 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z6602 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1154 24),Z4554,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z5192,Z1976,Z1976⟩,⟨Z2777,Z5746,Z2777,Z2777⟩⟩,⟨⟨Z277,Z3873,(R Z6722 u68 68),Z277⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z4711 u56 56) u120 120),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2209,(R (R Z5308 u56 56) u120 120),Z2209,Z2209⟩,⟨Z2999,(R (R Z5964 u68 68) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z533 u12 12),Z4168,(R Z7566 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1557 29),(R Z4815 u8 8),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z5461,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3206,Z6132,Z3206,Z3206⟩⟩,⟨⟨Z958,Z4374,Z958,Z958⟩,⟨(R Z1814 u103 103),(R Z4902 u8 8),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),Z5601,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3413,Z6384,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z6634 u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z1206 24),(R Z4592 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2032,Z5224,Z2032,Z2032⟩,⟨Z2828,(R (R Z5785 u56 56) u120 120),Z2828,Z2828⟩⟩,⟨⟨Z297,(R Z3978 u8 8),(R (R Z6856 u68 68) u108 108),Z297⟩,⟨(R u29 Z1471 29),(R Z4756 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,Z5333,Z2253,Z2253⟩,⟨Z3031,(R (R Z6004 u68 68) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R Z745 u16 16),Z4210,(R Z7748 u108 108),(R Z745 u16 16)⟩,⟨Z1606,(R Z4838 u8 8),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,(R Z6182 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u24 Z990 24),Z4422,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1831,Z5088,Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z5656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,Z6426,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z6662,(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R Z4640 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5251,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,(R (R Z4019 u8 8) u103 103),(R Z7106 u64 64),Z343⟩,⟨(R u93 Z1492 93),(R Z4774 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5381,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z6034 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z818 80),Z4256,(R Z7797 u108 108),(R u80 Z818 80)⟩,⟨Z1723,(R Z4858 u8 8),Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z5527,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3315 u120 120),(R Z6224 u74 74),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u29 Z1050 29),Z4470,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5134 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2649 u56 56),(R (R Z5702 u56 56) u120 120),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3547,(R Z6542 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R Z6687 u64 64),(R u1 Z201 1)⟩,⟨Z1360,(R (R Z4679 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2157,(R Z5285 u103 103),Z2157,Z2157⟩,⟨Z2982,(R (R Z5864 u56 56) u120 120),Z2982,Z2982⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4040 u8 8),(R Z7390 u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1509 29),(R (R (R Z4795 u8 8) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5424,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u92 Z3096 92),Z6082,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z906,Z4330,Z906,Z906⟩,⟨Z1760,(R (R Z4880 u8 8) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,(R Z6280 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1111 24),Z4528,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,Z5162,Z1946,Z1946⟩,⟨Z2681,Z5724,Z2681,Z2681⟩,⟨Z3619,Z6572,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39340 ok39340)
