import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s31962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 7896026205551489900678) (lf 7527028265980833103888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 810740300359565352) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 11141341222) (lf 6241755165) (lf 6241755165))) (node (node (lf 22541129293831) (lf 13087408144) (lf 22541129293831) (lf 22541129293831)) (node (lf 88255274414894044026257412) (lf 6346436649659320827928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 963864886713696300) (lf 4228243487) (lf 4228243487)) (node (lf 129757741613220) (lf 108862053990470) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 112711552966797) (lf 13087604776) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768365985928) (lf 6420223628153316507676) (lf 96768365985928) (lf 96768365985928)) (node (lf 13490495625) (lf 7822338321638029361206) (lf 13490495625) (lf 13490495625)) (node (lf 13724904574675183108148) (lf 936825693676175372) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659219) (lf 963880284506996808) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 10470015004) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 698134917183275016) (lf 16309199059) (lf 16309199059)) (node (lf 3309861) (lf 13288128568) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 1269787) (lf 7822203192758487072784) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 7822338313941447966760) (lf 31339772715033) (lf 31339772715033)) (node (lf 778271) (lf 966683) (lf 778271) (lf 778271))) (node (node (lf 92918464454789) (lf 107212585287704) (lf 92918464454789) (lf 92918464454789)) (node (lf 30239724216359) (lf 774702705234247704) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 95663954591790) (lf 680003) (lf 680003)) (node (lf 57731139051561) (lf 6493893499862860808200) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81604190059559036492267526) (lf 11544059948) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926672416805) (lf 7895981168451274506268) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 109959619084352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3187075) (lf 82473304375316) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605713) (lf 7527055295275178770462) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 698139315498287116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244337) (lf 13288521798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3162487) (lf 10000343173) (lf 10000343173)) (node (lf 846763051944411276) (lf 79173293441040) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 942187) (lf 936839992360697894) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 10940022812) (lf 5033271307) (lf 5033271307)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 819754092523339828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429720636300764741676) (lf 738665109437841416) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 95668451393582) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304007577741) (lf 810733703289798684) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747527) (lf 112163608428616) (lf 7449747527) (lf 7449747527)) (node (lf 3293449) (lf 10067181590) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957885309074) (lf 6715299469142098378768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 10603724830) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 698140415144149006) (lf 1761481) (lf 1761481)) (node (lf 3375425) (lf 90166933258276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 756694357259911184) (lf 2617368583) (lf 2617368583)) (node (lf 303139) (lf 6715317487938654404632) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 963864884029161516) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 108862053597240) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 10603749406) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 963853889584152600) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 7896161325630509187124) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 78074720927756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 954870335600754742) (lf 114908697059469) (lf 114908697059469)) (node (lf 34637770711055) (lf 7822320292945868685340) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416017) (lf 963886876946251860) (lf 5436416017) (lf 5436416017)) (node (lf 3375389) (lf 96768163708966) (lf 3375389) (lf 3375389))) (node (node (lf 87421443301523) (lf 85771570872336) (lf 87421443301523) (lf 87421443301523)) (node (lf 99517816152213) (lf 7379472340983537303592) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 891820483057057848) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31337759301653) (lf 6420241635954756255760) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 100066832859176) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810637) (lf 13154607172) (lf 1810637) (lf 1810637))) (node (node (lf 40133852274697) (lf 783709901133471768) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 7379454317788934766616) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 7527082325669036064814) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 114359612129360) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582794) (lf 878297596391964716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 7527028272577902870556) (lf 11745468587) (lf 11745468587)) (node (lf 614411) (lf 918834387998048310) (lf 614411) (lf 614411)) (node (lf 69826975162455) (lf 91268994875406) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161207443) (lf 954875284275494988) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 756691603112132638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 10402988040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3227943) (lf 950328) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 1286299) (lf 7822230214356251344912) (lf 1286299) (lf 1286299)) (node (lf 35737953443865) (lf 116559507521576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348688) (lf 792723704772952100) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001391241) (lf 774708756574732316) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196615) (lf 7895990173451506008088) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 7822338317239982850094) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 90169080578056) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387271) (lf 95668450885678) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403915789) (lf 6715398554930970476572) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 13690830912) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260675) (lf 114359142055956) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 1335392) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 6715425577628246376478) (lf 97318524526761) (lf 97318524526761)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391797) (lf 13959610448) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 112159850332176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 91269867929638) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 107212853723164) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241189) (lf 963853888912883736) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 900818886352961588) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 747672311913824264) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398543) (lf 98966985769012) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709976289488486564) (lf 7896026204447548293148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5033746447) (lf 13422559304) (lf 5033746447) (lf 5033746447)) (node (lf 3178765) (lf 792716004769005590) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 16308953267) (lf 918821191845249054) (lf 16308953267) (lf 16308953267)) (node (lf 1745049) (lf 792718756098211854) (lf 1745049) (lf 1745049)) (node (lf 3506497) (lf 91266444886054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 7822122132363240767512) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 7527172396562072010796) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 891820488761327684) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 878296496611885096) (lf 95117487743115) (lf 95117487743115)) (node (lf 57728185999369) (lf 83571340214296) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 117659824472116) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316510998665) (lf 112163272884288) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943850287122169870) (lf 918820092333621276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750363153) (lf 14362083414) (lf 53331750363153) (lf 53331750363153)) (node (lf 3490077) (lf 130853024677926) (lf 3490077) (lf 3490077))) (node (node (lf 118208171548823) (lf 6420178585559972954128) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241173652) (lf 774711503340535848) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827019) (lf 1071941933398343700) (lf 1827019) (lf 1827019)) (node (lf 3342675) (lf 936857581124190278) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1261038683667218452) (lf 7527046280379342618640) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 100617260679318) (lf 954855485616947240) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510338135) (lf 13959913552) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869319544422404) (lf 819744752580083736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 92369177608216) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 7527091332868290822190) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 10402840680) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 878301994438541356) (lf 25840603766799) (lf 25840603766799)) (node (lf 15772016811) (lf 92369446043676) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 954863185017077814) (lf 1679437) (lf 1679437)) (node (lf 1007731) (lf 114358739402766) (lf 1007731) (lf 1007731))) (node (node (lf 29139004465171) (lf 13691805772) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 756691607272882206) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 882790748243132424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3457321) (lf 13154189380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1286173) (lf 7527091316375616405520) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 11275075624) (lf 499763) (lf 499763)) (node (lf 193520556818512) (lf 90170356203556) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 6198790635083801870468) (lf 819744752848519196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774343) (lf 7527082313574408159256) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412128261) (lf 954858784957300782) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040960235) (lf 107761266884616) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 918829992434565166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307651596) (lf 7895990175650529263644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 14227767360) (lf 130306155323533) (lf 130306155323533)) (node (lf 3350935) (lf 792714902036152340) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190661) (lf 1032227) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318457409704) (lf 819741997895434270) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134471) (lf 891797947766325260) (lf 14430134471) (lf 14430134471)) (node (lf 3178809) (lf 130857722298476) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 117657408552976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 819749694476828716) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 891809493645049904) (lf 1876131) (lf 1876131))) (node (node (lf 24740152582155) (lf 810734798842003486) (lf 24740152582155) (lf 24740152582155)) (node (lf 31338833174537) (lf 7822320290746845429784) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 98964502741044) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 98966986031156) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709976289488437388) (lf 900805692213428252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449665551) (lf 116561923440716) (lf 7449665551) (lf 7449665551)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 6346382602065745772560) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 954849990877544478) (lf 31339638579221) (lf 31339638579221)) (node (lf 761939) (lf 936833944174329870) (lf 761939) (lf 761939)) (node (lf 3227973) (lf 936845484885475376) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 918841536031588368) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 6346391613663047041048) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 918828888426643500) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1062957274601717828) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 819747494782369827) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 6715326497336932417564) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 900819985864589366) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986896947) (lf 9395699724) (lf 7986896947) (lf 7986896947))) (node (node (lf 792713258540826760) (lf 6442999872) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155303) (lf 954848889352650780) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027423888) (lf 85221547401228) (lf 14027423888) (lf 14027423888)) (node (lf 3440927) (lf 107763951239216) (lf 3440927) (lf 3440927))) (node (node (lf 118209782145171) (lf 7379409277394614468624) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 792718756635082774) (lf 1663131) (lf 1663131)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 10268893333) (lf 6641611572038928285712) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813353) (lf 7527172394363048755240) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 15972810779) (lf 778327) (lf 778327))) (node (node (lf 92918464454791) (lf 954870333587488792) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 774702703086764056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452080) (lf 819750798149206062) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497675) (lf 900827139401121836) (lf 2080497675) (lf 2080497675)) (node (lf 26941055131661) (lf 6715389547731715719196) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 100064014630966) (lf 59928820162573) (lf 59928820162573)) (node (lf 14093884496544902398014) (lf 738668407972724750) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189333009) (lf 7822194193255813709854) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916693) (lf 1062934733338279944) (lf 14295916693) (lf 14295916693)) (node (lf 3359023) (lf 114362497499206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3228021) (lf 2483200005) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 900799095143661584) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 783720897457799212) (lf 516123) (lf 516123)) (node (lf 827459) (lf 90170356318244) (lf 827459) (lf 827459))) (node (node (lf 7379454317793767399558) (lf 900827138327379996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 7527091320773662916632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 117659421818926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 130851011411976) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 11677319203) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130303739125925) (lf 7379508363183486566428) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 117656200593472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3547567) (lf 10066788374) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 5756068777307456864272) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 819742002056183838) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1071941932861472780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3473723) (lf 966772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459926) (lf 6198808653873847435288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1071953475719790619) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 954870333990141982) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786647049) (lf 112160387203096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575395639430) (lf 7822338320538517733428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438291503) (lf 882780300735184904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10035389090457605750792) (lf 98966986276916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 85768349941788) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448841) (lf 963882478899740748) (lf 5436448841) (lf 5436448841)) (node (lf 3162391) (lf 11006705700) (lf 3162391) (lf 3162391))) (node (node (lf 47830836371475) (lf 702640711002193936) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 10604232734) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 85221681577998) (lf 778323) (lf 778323)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 79171280199696) (lf 13355901063) (lf 13355901063)) (node (lf 55528894341157) (lf 7822131139562495524888) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 954857685445673004) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 936857584546742342) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 900812295390167080) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002340) (lf 711654509474201628) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912455614601) (lf 100062001102902) (lf 114912455614601) (lf 114912455614601)) (node (lf 1675403390463279188) (lf 9396207628) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 936845489248256136) (lf 1597504) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458762415) (lf 117658213859356) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 107762542403652) (lf 5839167571) (lf 5839167571)) (node (lf 3178789) (lf 130853695766576) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145159) (lf 6346436645261274316816) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 810740296198815784) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 85222218334230) (lf 6510321741) (lf 6510321741)) (lf 3539287))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 7896026205551422750854) (lf 7822176171160722800656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 7379517376979811090472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804045) (lf 11812429872) (lf 14832804045) (lf 14832804045))) (node (node (lf 40133315338247) (lf 878287699444989976) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517413531813) (lf 6420223625954293252120) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 11543511084) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 114359612014672) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 783720896249823267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 6641584557038233780252) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 7896125297933001785398) (lf 14027399305) (lf 14027399305)) (node (lf 1675403389523623988) (lf 81373390077966) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 6346436652957855711262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 698136016694919176) (lf 14295916691) (lf 14295916691)) (node (lf 3326245) (lf 13959299128) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 237595) (lf 95667175669776) (lf 237595) (lf 237595)) (node (lf 35737953542185) (lf 918826689403387944) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523603999) (lf 1269878) (lf 8523603999) (lf 8523603999))) (node (node (lf 110510650499205) (lf 878288799225069596) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811084653856798556166) (lf 94568200896536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 11677466670) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 7674485120582419595272) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 11543273516) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926672416781) (lf 774704904257503260) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 954875276826345536) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195139) (lf 9932570644) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416572945) (lf 783713203023888414) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 698140415009931276) (lf 1761367) (lf 1761367)) (node (lf 3309873) (lf 13959495760) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3211639) (lf 11074084997) (lf 11074084997)) (node (lf 990878240020267148) (lf 7527172381168909221904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 783720901618548780) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 91269867831334) (lf 942147) (lf 942147))) (node (node (lf 80396297311661228071944203) (lf 10469531676) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26940786663461) (lf 819738703521300504) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7822239241346715402292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726093) (lf 738665112659066888) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 819754099167117364) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304812884133) (lf 819740898383806492) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436399631) (lf 918844283602698312) (lf 5436399631) (lf 5436399631)) (node (lf 3326217) (lf 10067279894) (lf 3326217) (lf 3326217))) (node (node (lf 7822230218758660702340) (lf 684626312492679184) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 86869874835486) (lf 12148170899) (lf 12148170899)) (node (lf 1761433) (lf 10403037198) (lf 1761433) (lf 1761433)) (node (lf 3408193) (lf 792724797640802342) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 774708755769425936) (lf 2617434119) (lf 2617434119)) (node (lf 319523) (lf 702645109048705048) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 94564442964012) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 10402725944) (lf 1990819) (lf 1990819))) (node (node (lf 81000833945388945089052676) (lf 13087522846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339370061833) (lf 117657945423896) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874311) (lf 116560312827956) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344877742) (lf 6493893502061884063756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223377) (lf 14227865684) (lf 6510223377) (lf 6510223377)) (node (lf 3391773) (lf 11140530214) (lf 3391773) (lf 3391773))) (node (node (lf 100615582834835) (lf 702640715162943504) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 7527046293573482151976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643)) (node (lf 3359055) (lf 114356189265976) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 31337759301641) (lf 6641602564839673528336) (lf 31337759301641) (lf 31337759301641)) (node (lf 855784546461073558) (lf 819747499614322728) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832738461) (lf 13288128539) (lf 14832738461) (lf 14832738461))) (node (node (lf 79790579942186610048679940) (lf 878297595049787416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 7527028270378879615000) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 129752774836328) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 810742501865848876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234443) (lf 7822176177757792567324) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 7896161326730020814902) (lf 15772262603) (lf 15772262603)) (node (lf 69826975031351) (lf 96766553096206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 112156629106755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 7379454321087469649950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 738675560167014408) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 966712) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 1302683) (lf 98965710602256) (lf 1302683) (lf 1302683)) (node (lf 11511025036863824265240) (lf 954855488435683368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401457348688) (lf 90170355810340) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187435657) (lf 878296495806578716) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338443943) (lf 95667712540696) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 918829987938271278) (lf 1613893) (lf 1613893)) (node (lf 1621353597059530792) (lf 91268592222216) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 96217938927759) (lf 900815593925050414) (lf 96217938927759) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 783712101364776988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871693) (lf 112158642372672) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293443) (lf 9932963860) (lf 3293443) (lf 3293443))) (node (node (lf 86321931657349) (lf 786499) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526737) (lf 7379508364282998194206) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856248672326) (lf 792718755963994124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522869) (lf 15972810856) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 1302559) (lf 918813497277120528) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 7896017206044386557996) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 91269867946022) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 31339370061863) (lf 83569326686232) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839069255) (lf 918833285130879028) (lf 5839069255) (lf 5839069255)) (node (lf 15906676909) (lf 792708304966385672) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175837705) (lf 918833285130903604) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707655931444491223180) (lf 819740900531290140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449698319) (lf 13422805064) (lf 7449698319) (lf 7449698319)) (node (lf 3195149) (lf 792716005574311958) (lf 3195149) (lf 3195149))) (node (node (lf 17044108140563) (lf 684626316653428752) (lf 17044108140563) (lf 17044108140563)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646745) (lf 85221681070094) (lf 1646745) (lf 1646745)) (node (lf 3522881) (lf 1062940778772758566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 107212047908880) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 891820486613844036) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 783718705078321192) (lf 112709673787531) (lf 112709673787531)) (node (lf 89462576903014139050622984) (lf 10201579544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120437257) (lf 963869284760207412) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 90169349013516) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697043081) (lf 116553870237760) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524510375) (lf 112160655638556) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724066449) (lf 14362329174) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522845) (lf 11141021734) (lf 3522845) (lf 3522845))) (node (node (lf 100615582834823) (lf 6641539514444890226704) (lf 100615582834823) (lf 100615582834823)) (node (lf 99517749035156) (lf 7379481348182792060968) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 1261038683667218440) (lf 7822194185559232315408) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 104465886920854) (lf 92365419708456) (lf 104465886920854) (lf 104465886920854)) (node (lf 794719) (lf 13959651408) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209030) (lf 89620398735384) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229436549) (lf 756688308737998872) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 7822239238048180518958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 1071986464089030764) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080514063) (lf 94568939257900) (lf 2080514063) (lf 2080514063)) (node (lf 8633859947400709554314) (lf 756690507761254428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 117659958689846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007723) (lf 130851414065166) (lf 1007723) (lf 1007723))) (node (node (lf 46731190509587) (lf 112161125810252) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200348022960848916) (lf 891797947497889800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3375405) (lf 130855037943876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 10478020865789331144716) (lf 7822239221555506102288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 92367433236520) (lf 499755) (lf 499755)) (node (lf 193520556802128) (lf 1062939682415673380) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7379382255801213173892) (lf 878301993364799516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 116559910174766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 108860778528776) (lf 15906726091) (lf 15906726091))) (node (node (lf 711647915559436422) (lf 918829986596020270) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 90673421238059478307602444) (lf 783712103512260636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 116556688949312) (lf 130306960629957) (lf 130306960629957)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 117110136316053) (lf 1335422) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409680) (lf 7822239229252087496734) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134423) (lf 936833944040112140) (lf 14430134423) (lf 14430134423)) (node (lf 3326265) (lf 15838658668) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 122606218043535) (lf 9664462864) (lf 122606218043535) (lf 122606218043535)) (node (lf 1400987) (lf 7527091331768779194412) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 936845489918836784) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 86865915412510) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999399) (lf 109961363914776) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 7527172400960118521908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735147) (lf 792708308187611144) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035244958226898321416) (lf 98962489499700) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1433647) (lf 918820090991345692) (lf 1433647) (lf 1433647)) (node (lf 12322848423588385046542) (lf 954875279644983372) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 3457297) (lf 11006312484) (lf 3457297) (lf 3457297))) (node (node (lf 47830836387863) (lf 6420169578360718196752) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412517) (lf 117658348077086) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 85221681463310) (lf 761931) (lf 761931)) (node (lf 3293509) (lf 96764003024944) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 6420178589958019465240) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 819747502097350696) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121824393) (lf 711654507326717980) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512069) (lf 918834384642506806) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395719213236274) (lf 114358605185036) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 936828446616682632) (lf 524323) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027391120) (lf 85221681618958) (lf 14027391120) (lf 14027391120)) (node (lf 3473695) (lf 108863462883376) (lf 3473695) (lf 3473695))) (node (node (lf 100615985488007) (lf 7526983229984559317008) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 783718700582027304) (lf 31339772698647) (lf 31339772698647)) (node (lf 999920077649821850) (lf 882790749182656534) (lf 999920077649821850) (lf 999920077649821850)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 10268893321) (lf 6715398548333900709904) (lf 10268893321) (lf 10268893321)) (node (lf 31339772813337) (lf 7896107275837910876200) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523604055) (lf 15973179502) (lf 8523604055) (lf 8523604055))) (node (node (lf 110510650499207) (lf 10939990040) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 7527046284777389129752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 918829986595995694) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 6493884492663606050824) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 918828892922937388) (lf 25840603750407) (lf 25840603750407)) (node (lf 24741897609229) (lf 774704902110019612) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 12214845494) (lf 59928551661581) (lf 59928551661581)) (node (lf 14093884496544365527102) (lf 8781388847497343172622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622097) (lf 94568603549726) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832804037) (lf 1071941932593037320) (lf 14832804037) (lf 14832804037)) (node (lf 3457327) (lf 13288407110) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 85837127663780156267462668) (lf 918813493921579024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 7527055302971760164908) (lf 1007679) (lf 1007679)) (node (lf 876647) (lf 792724804284579878) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399556) (lf 918841536836894748) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 7822239225953552613400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 11677728814) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930564993069) (lf 9127755784) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 783713206178758790) (lf 11678277678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739125901) (lf 7822230220953321111580) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 786496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283269) (lf 6198790635077291409424) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 918821190502973470) (lf 3691421747) (lf 3691421747)) (node (lf 14430150857) (lf 85221547343884) (lf 14430150857) (lf 14430150857)) (node (lf 3506491) (lf 747687701855387684) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 999903581552459918) (lf 6346382606463792283672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 819749698637578284) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1071953478740197424) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 963877533244899358) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128485) (lf 918817895323631640) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 7674737322161552801800) (lf 8523735087) (lf 8523735087))) (node (node (lf 10035389090457605734408) (lf 100066497396790) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61026184060943) (lf 10469507100) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223437) (lf 13690994764) (lf 6510223437) (lf 6510223437)) (node (lf 3277079) (lf 130852890460196) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 7379400270195359711248) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987297813) (lf 6420241649148895789096) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 698140415546802196) (lf 778315) (lf 778315)) (node (lf 3293511) (lf 882802290967740464) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 711652310450946072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 108862053875782) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 918826693899681832) (lf 112711552868493) (lf 112711552868493)) (node (lf 792726454291169416) (lf 86871887822876) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512009) (lf 12214337590) (lf 13490512009) (lf 13490512009)) (node (lf 1675403390463279156) (lf 7674584201973245181964) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 936845489248239752) (lf 13087260736) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403519221903) (lf 963856090620674076) (lf 131403519221903) (lf 131403519221903)) (node (lf 7718215763) (lf 129752774959212) (lf 7718215763) (lf 7718215763)) (node (lf 3195173) (lf 11812110384) (lf 3195173) (lf 3195173))) (node (node (lf 7895918115861830975622) (lf 6420223621556246741008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258023) (lf 7527082322370501181480) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 1071941933532561430) (lf 6510321693) (lf 6510321693)) (lf 3359067))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 7822239234749645635624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 1269816) (lf 1810645) (lf 1810645))) (node (node (lf 13745036271621) (lf 878294296514854936) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119098552453) (lf 6715371531134182948888) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 11543756844) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 1062963871671484496) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 783720904101576748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154485291) (lf 756690503600504860) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 918834385984782390) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826975260759) (lf 82472901722126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161191059) (lf 954875282128011340) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 6420223629252828135454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 698139315229851656) (lf 16309215443) (lf 16309215443)) (node (lf 3162407) (lf 852024) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 253979) (lf 783705508455759888) (lf 253979) (lf 253979)) (node (lf 35737953542169) (lf 112161460944936) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 1007734) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325701) (lf 756694358065217564) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 774702707247513624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 95665967857710) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 81372987424776) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538124849165) (lf 94568469331996) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 963882476215304256) (lf 130306155323595) (lf 130306155323595)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 117660831432790) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215841098488869093392) (lf 95668115193886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 10403020812) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326257) (lf 130855843250256) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 990895282651873428) (lf 109960827043856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 810742495222071340) (lf 1548459) (lf 1548459)) (node (lf 942115) (lf 1062940781927301158) (lf 942115) (lf 942115))) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 918817891968090136) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854089) (lf 819754092724666420) (lf 26939175854089) (lf 26939175854089)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 954873080621727816) (lf 7449747471) (lf 7449747471)) (node (lf 3391755) (lf 10067296278) (lf 3391755) (lf 3391755))) (node (node (lf 7822230220957683957892) (lf 7526956208386795044880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 1745097) (lf 738675560569667598) (lf 1745097) (lf 1745097)) (node (lf 3440961) (lf 792724800862027814) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 774698305241579536) (lf 4764917767) (lf 4764917767)) (node (lf 352291) (lf 7379400274593406222360) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 11543248940) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 130852286480440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 107212987940894) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728186064937) (lf 963853891597418520) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453641) (lf 954862085505450036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040935598) (lf 7674485122781442850828) (lf 16040935598) (lf 16040935598))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 91276186993368266130636814) (lf 900805695837372444) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 116556689047636) (lf 53331750395977) (lf 53331750395977)) (node (lf 3440925) (lf 108862791794726) (lf 3440925) (lf 3440925))) (node (node (lf 87421443301511) (lf 6198817656675055681552) (lf 87421443301511) (lf 87421443301511)) (node (lf 846776247694688404) (lf 7895981175048344272936) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 936833944576983060) (lf 1810587) (lf 1810587)) (node (lf 3408207) (lf 7674737355146901635140) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 6715389541134645952528) (lf 31337759285257) (lf 31337759285257)) (node (lf 104465887019174) (lf 900812289283194920) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810589) (lf 13288824902) (lf 1810589) (lf 1810589))) (node (node (lf 79791760533807327459983364) (lf 810737553325326360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 7895963151853741735960) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015575691422) (lf 810743598894448686) (lf 105015575691422) (lf 105015575691422)) (node (lf 7986864231) (lf 130852286480488) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582788) (lf 878300894926897196) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15772000427) (lf 7895963154052764991516) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 954863183003811894) (lf 13758980235) (lf 13758980235)) (node (lf 13798700558169410289718) (lf 9529917454) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 7895963155152276619294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 747682759421771784) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309863) (lf 108864805060676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 1269907) (lf 810727106220032016) (lf 1269907) (lf 1269907)) (node (lf 11511056563710483300376) (lf 963862685677174824) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 193520556818524) (lf 882795697320525860) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110512261177481) (lf 783715955829489692) (lf 110512261177481) (lf 110512261177481)) (node (lf 100616656707719) (lf 783709906502271000) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 112161863598126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353596925313064) (lf 96766150443016) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 96217938911371) (lf 900827139535339566) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 7527055294175667142684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 963886874261880896) (lf 130306155323589) (lf 130306155323589)) (node (lf 3318163) (lf 9933062164) (lf 3318163) (lf 3318163))) (node (node (lf 99516339658901) (lf 1597536) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524493969) (lf 7896017198347805163550) (lf 97318524493969) (lf 97318524493969)) (node (lf 12617996332616565440534) (lf 85221546852364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3359031) (lf 950376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 96767425577008) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26940786663433) (lf 10201071640) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821732469624815622) (lf 963869282075672628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906480301) (lf 7231916385199915925512) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361882121) (lf 954870335466537012) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709976289488486540) (lf 100066027552796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862215) (lf 7896161338824648720460) (lf 7449862215) (lf 7449862215)) (node (lf 3244301) (lf 792716005708529686) (lf 3244301) (lf 3244301))) (node (node (lf 30238247673875) (lf 5829873768000938803216) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 918821193858514974) (lf 1482805) (lf 1482805)) (node (lf 117661972889752) (lf 882790748645785614) (lf 117661972889752) (lf 117661972889752)) (node (lf 3547567) (lf 882802288551723056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 900809545336029200) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 85772107743256) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 936856485035114564) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 810740302842593320) (lf 95118293049483) (lf 95118293049483)) (node (lf 89464347826477860678582308) (lf 6198817663272125448220) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259970569) (lf 12080382004) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 91268860657676) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559501) (lf 116561319460928) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 918820094346887196) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423944) (lf 1032288) (lf 14027423944) (lf 14027423944)) (node (lf 3359007) (lf 11141038118) (lf 3359007) (lf 3359007))) (node (node (lf 100615985488019) (lf 6715326490739862650896) (lf 100615985488019) (lf 100615985488019)) (node (lf 846776247694688404) (lf 7527055300772736909352) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 1261038683667202056) (lf 94567664025616) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 855784546461073558) (lf 11274813480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523620447) (lf 1269864) (lf 8523620447) (lf 8523620447))) (node (node (lf 79791760605869320014209028) (lf 107212584779800) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702576) (lf 819750796135940142) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 130852286546030) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154255887) (lf 107213926957100) (lf 3154255887) (lf 3154255887)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 963870384271835190) (lf 59928820162629) (lf 59928820162629)) (node (lf 15839494332) (lf 9530408974) (lf 15839494332) (lf 15839494332))) (node (node (lf 29139004497941) (lf 963886881576763476) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365777) (lf 774706001621647390) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262509879316) (lf 936833943771676680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3391789) (lf 13154287684) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 100065222246416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 11275321384) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1071946881670430756) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 89620667170844) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 810731504266543128) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 954858786970566702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 114358336749576) (lf 15906726059) (lf 15906726059))) (node (node (lf 783705509597364358) (lf 918841538044854318) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304007577771) (lf 95667980976156) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 117654187327552) (lf 130305886822541) (lf 130305886822541)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 1032259) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318457376912) (lf 819742000042917918) (lf 97318457376912) (lf 97318457376912)) (node (lf 14967038151) (lf 85221547245580) (lf 14967038151) (lf 14967038151)) (node (lf 3359035) (lf 15972860014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 9664708624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855787295240175770) (lf 7822239236948668891180) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990887) (lf 96767425970224) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 918823944785068062) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241161) (lf 7822338305145354944536) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 7822320306140008218676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324271) (lf 74773770469384) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389073414974177288) (lf 12080930868) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026184060971) (lf 954848888547180572) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920488879407054862) (lf 963882476886474828) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 3522833) (lf 108862657576996) (lf 3522833) (lf 3522833))) (node (node (lf 30238247673863) (lf 6641530507245635469328) (lf 30238247673863) (lf 30238247673863)) (node (lf 31339638464533) (lf 963857190132301854) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 1062934733740933134) (lf 1007709) (lf 1007709)) (node (lf 3342661) (lf 96764808331312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 55528894308389) (lf 6641539518842936737816) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 918828890439909420) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 107762542346308) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 878301994170105896) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121808009) (lf 7526983236581629083676) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 954863182198341686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309174450) (lf 130851279847436) (lf 16309174450) (lf 16309174450))) (node (node (lf 7674638247921714299016) (lf 1335360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221927) (lf 954848891365916700) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912656949392) (lf 90170356359204) (lf 114912656949392) (lf 114912656949392)) (node (lf 3490079) (lf 114361021104176) (lf 3490079) (lf 3490079))) (node (node (lf 118208171532423) (lf 86871082516496) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 95668786282536) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 891797948437413910) (lf 1810525) (lf 1810525)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 10268876937) (lf 7379481334988652527632) (lf 10268876937) (lf 10268876937)) (node (lf 35737953558569) (lf 109962437656616) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 15972917358) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 954858784151830574) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497671) (lf 918841537910636588) (lf 2080497671) (lf 2080497671)) (node (lf 33538393350181) (lf 7527046286976412385308) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 954873077803057216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 115457101795695841518534718) (lf 7674638246268285353998) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 46732801187861) (lf 116561319805012) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 774706005782396958) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 85221278924808) (lf 14832803989) (lf 14832803989)) (node (lf 3178801) (lf 130855172161606) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 103914386137229) (lf 954842291477413904) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 7822203208151649861676) (lf 417835) (lf 417835)) (node (lf 942183) (lf 882796796832153638) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 954870333855924252) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 7896026202248525037592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 95665968119854) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162339885) (lf 9127772168) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1187857) (lf 11677491246) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 7896017197248293535772) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 8456503360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529))) (node (node (lf 6641530511650192507012) (lf 6346364587667236257808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7717953587) (lf 954849988058808350) (lf 7717953587) (lf 7717953587)) (node (lf 1761493) (lf 85221547360268) (lf 1761493) (lf 1761493)) (node (lf 3522875) (lf 747687705076613156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 98966985793588) (lf 4764803079) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 918828887084367916) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 96767426084912) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 89620801650718) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 112162266251316) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538450182190) (lf 891787499989942280) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79724190736521) (lf 100060054945846) (lf 79724190736521) (lf 79724190736521)) (node (lf 25841409253391) (lf 85770363207708) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 112158642536524) (lf 5436448785) (lf 5436448785)) (node (lf 3424537) (lf 11006804004) (lf 3424537) (lf 3424537))) (node (node (lf 47832447049751) (lf 7526974222785304559632) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 6641602578033813061672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 738675560972320788) (lf 680011) (lf 680011)) (node (lf 3391821) (lf 891809490222497840) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 86871619387416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 954857687458938924) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 918841537642201128) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919873962120) (lf 711654511487467548) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027399365) (lf 100064014368822) (lf 14027399365) (lf 14027399365)) (node (lf 1675403390463148084) (lf 747674507715854348) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1543675923) (lf 918844280247222339) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 10469769244) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 130852286586990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3227941) (lf 11812126768) (lf 3227941) (lf 3227941))) (node (node (lf 7896026205551489900690) (lf 6715371526736136437776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633258007) (lf 7822230227550390878248) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820749) (lf 85222218432534) (lf 6241820749) (lf 6241820749)) (lf 3391835))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 13745439023113) (lf 756683910691487760) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 819747497601056808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 13153894427) (lf 14832803997) (lf 14832803997))) (node (node (lf 22541666230281) (lf 878296495538143256) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 756688304577249304) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1071971070926241872) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046280383705464964) (lf 783720897659125804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251147) (lf 7379454319987958022172) (lf 3020251147) (lf 3020251147)) (node (lf 630859) (lf 112162400469046) (lf 630859) (lf 630859)) (node (lf 69826975260727) (lf 90169483231246) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12013723795) (lf 954875276826345539) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 6641584558137745408030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 698140414741495816) (lf 14430134419) (lf 14430134419)) (node (lf 3211559) (lf 15838576696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 221195) (lf 810727102059282448) (lf 221195) (lf 221195)) (node (lf 31339638497305) (lf 954855486422417448) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967029918) (lf 747687708499165220) (lf 14967029918) (lf 14967029918))) (node (node (lf 110512261111941) (lf 878294296783290396) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 7527055291976643887128) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 109962840309806) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 82472499068936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 878301994572759086) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723173) (lf 774704906270769180) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 112156629106752) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227907) (lf 108861583835156) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 786467) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 783713205037154334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426781003799) (lf 738675560435449868) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277107) (lf 13959594064) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 990895282651873420) (lf 7822338300747308433424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 7379508371979579588652) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 89620667678748) (lf 11476770955) (lf 11476770955)) (node (lf 22542605918217) (lf 954846689523925016) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 819754096684089396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900154029) (lf 747672308692598792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 878301994975412276) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936768500368374268044) (lf 7822239228152575868956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449698375) (lf 117661166649416) (lf 7449698375) (lf 7449698375)) (node (lf 3457291) (lf 792716001547780118) (lf 3457291) (lf 3457291))) (node (node (lf 7822230220957885309060) (lf 7822104113566684741648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 7822338308443889827870) (lf 12282388627) (lf 12282388627)) (node (lf 14295834777) (lf 747682759824424974) (lf 14295834777) (lf 14295834777)) (node (lf 3473729) (lf 882796790993584166) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 878296495001272336) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 7526974227183351070744) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 94566456229932) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 891820483057057819) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720907) (lf 774711505823563816) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727649128457) (lf 10201333784) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 963869282746941492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040902830) (lf 81373255860236) (lf 16040902830) (lf 16040902830))) (node (node (lf 114910844559503) (lf 109964249595968) (lf 114910844559503) (lf 114910844559503)) (node (lf 91277957943850287122169894) (lf 7822338307344378200092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 14228111444) (lf 53331750395921) (lf 53331750395921)) (node (lf 3473693) (lf 114360350015526) (lf 3473693) (lf 3473693))) (node (node (lf 100615985504407) (lf 6346391609265000529936) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366241173668) (lf 94569274638376) (lf 103366241173668) (lf 103366241173668)) (node (lf 1827027) (lf 85222084116500) (lf 1827027) (lf 1827027)) (node (lf 3457359) (lf 936856481612562500) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 1261021641035644936) (lf 7379472327789397770256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104465887019158) (lf 918826688061112360) (lf 104465887019158) (lf 104465887019158)) (node (lf 1826911) (lf 13959299099) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605864921497911300) (lf 878300893584719896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 756688306724732952) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 819750793988456494) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 10402824296) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 756690505747988508) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 116560447045686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1040507) (lf 108861181181966) (lf 1040507) (lf 1040507))) (node (node (lf 15944596496403) (lf 13690830915) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 92369580261406) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 792718755695558664) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326247) (lf 114362363281476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 1269899) (lf 819734301314039824) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 117659019165736) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261243017) (lf 878297595318222876) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 7379508360984463310872) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 7896161322331974303790) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449976939) (lf 9127264264) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 918829986595848227) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421184014633310388236) (lf 7822203199355556839452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 116554675683392) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326211) (lf 9933078548) (lf 3326211) (lf 3326211))) (node (node (lf 117108525703317) (lf 10939777120) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390276241) (lf 98966650126366) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 882790748511567884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424567) (lf 966760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 954842294296150032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 810742499382820908) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 882802294390292528) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 83571339952152) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023044231) (lf 12080119860) (lf 127008023044231) (lf 127008023044231)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398541) (lf 963877534721294388) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707709974640019669132) (lf 819740902544556060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375923727) (lf 954875277631717452) (lf 6375923727) (lf 6375923727)) (node (lf 3293453) (lf 91270471270436) (lf 3293453) (lf 3293453))) (node (node (lf 17044108140551) (lf 6198808649475800924176) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333)) (node (lf 3195205) (lf 891809487940681776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 702645113209454616) (lf 1466531) (lf 1466531)) (node (lf 1548445) (lf 7896125292435443646508) (lf 1548445) (lf 1548445)) (node (lf 7852630117) (lf 107762542248004) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 878300894658461736) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318121824421) (lf 6346391615862070296604) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 12080627764) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896979) (lf 96766418878476) (lf 7986896979) (lf 7986896979))) (node (node (lf 114910844559497) (lf 10939531328) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221931) (lf 7896161312436369653788) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912656949392) (lf 85221278965768) (lf 114912656949392) (lf 114912656949392)) (node (lf 3408159) (lf 11811618864) (lf 3408159) (lf 3408159))) (node (node (lf 118208171532435) (lf 711647910256951312) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366241058964) (lf 7822203205952626606120) (lf 103366241058964) (lf 103366241058964)) (node (lf 1728667) (lf 747682760361295894) (lf 1728667) (lf 1728667)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 84122774184073) (lf 774698309201002512) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 92367432974376) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 15838961772) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432583) (lf 918817891968114712) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 6715389545532692463640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669808) (lf 100067235512366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6912794663) (lf 5239505895649074839560) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055131685) (lf 6641602571436743295004) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 12214599734) (lf 44535388872717) (lf 44535388872717)) (node (lf 14093884496544902529118) (lf 9530425358) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 7527046288075924013086) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 85221278810120) (lf 14295916741) (lf 14295916741)) (node (lf 3457325) (lf 13154304068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 819734305474789392) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 942181) (lf 90170356301860) (lf 942181) (lf 942181))) (node (node (lf 7379454317793297612932) (lf 107212853215260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 819738699360550936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 963865984212058158) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1071986469458493610) (lf 9127657480) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206245908618) (lf 954870335063883822) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 95119232770189) (lf 783712105525526556) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 14362001472) (lf 130306960629901) (lf 130306960629901)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 1597566) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318323159184) (lf 100066161770526) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430036119) (lf 1062934733606715404) (lf 14430036119) (lf 14430036119)) (node (lf 3391803) (lf 15972876398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 999886538786652302) (lf 5829873772398985314328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 819749696624312364) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1062946279485440048) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 918841536971112478) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339370061861) (lf 7896125281440327368728) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466154191170060422) (lf 900818889976905780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 7674728314962298044424) (lf 8523735143) (lf 8523735143))) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189316623) (lf 963856087936139292) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 117661435084876) (lf 1712209) (lf 1712209)) (node (lf 3195157) (lf 114360215797796) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 6715317483540607893520) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 10603986974) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 1071941932995690510) (lf 761883) (lf 761883)) (node (lf 3162439) (lf 96764942549040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 89619862126608) (lf 11208417415) (lf 11208417415)) (node (lf 29140078338053) (lf 711652308303462424) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 7896161321232462676012) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 107762542362692) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 92369916002344) (lf 95118293082253) (lf 95118293082253)) (node (lf 792726454291169416) (lf 7822131141761518780444) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399367) (lf 963870381587300406) (lf 14027399367) (lf 14027399367)) (node (lf 64329148440629) (lf 9396191244) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 936845489248256140) (lf 548928) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015240155279) (lf 963856088607408156) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 96767426125872) (lf 1728595) (lf 1728595)) (node (lf 3522847) (lf 11812012080) (lf 3522847) (lf 3522847))) (node (node (lf 118209782210711) (lf 711647914417700880) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 783718702595293224) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 936833944711200790) (lf 6510321749) (lf 6510321749)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 84122707067016) (lf 7527055287578597376016) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953558553) (lf 900812292907139112) (lf 35737953558553) (lf 35737953558553)) (node (lf 1040479) (lf 1269876) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 963865983540789294) (lf 614467) (lf 614467)) (node (lf 130857387475110) (lf 78074452492296) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3154370575) (lf 954870334929666092) (lf 3154370575) (lf 3154370575)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 13422362688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 3162371) (lf 1071934784022183950) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 14362001443) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941055115281) (lf 783713200876404766) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295802005) (lf 698136016963354636) (lf 14295802005) (lf 14295802005)) (node (lf 3211569) (lf 13288505414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 121506572181645) (lf 9664200720) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 7895990184446622285868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843843) (lf 891803996086911014) (lf 843843) (lf 843843))) (node (node (lf 2885787659) (lf 85768349966364) (lf 2885787659) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 819738701508034584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 11677974574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639370194860933196) (lf 6125057697579801018376) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9346855575561) (lf 13087653934) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577765) (lf 98966515908636) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436432455) (lf 1032256) (lf 5436432455) (lf 5436432455)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 7822122132367603810436) (lf 6641512492847125954576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 92487031301390908245950482) (lf 86867861569566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150809) (lf 698139315632504846) (lf 14430150809) (lf 14430150809)) (node (lf 3350935) (lf 792723698129174564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 878285499884830736) (lf 1543626759) (lf 1543626759)) (node (lf 1335331) (lf 6641530511643681980440) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 954857684640202796) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 107762541953080) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 10940039198) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999397) (lf 954846692342661144) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 918833288486420532) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040935654) (lf 936823496263729160) (lf 16040935654) (lf 16040935654))) (node (node (lf 97316511015053) (lf 918834384642531382) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026049810447) (lf 7527172387765978988572) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 13691240524) (lf 6510223433) (lf 6510223433)) (node (lf 3490073) (lf 11006820388) (lf 3490073) (lf 3490073))) (node (node (lf 84023517546404981246148614) (lf 7822122127965194256400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 774711499179786280) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608356753915930) (lf 747682760227078164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440973) (lf 936845486496284720) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (node (lf 88255274414891845003001860) (lf 711652312464211992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 117659287601196) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 1071965573368102982) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 11275624488) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768366002312) (lf 6346436651858344083484) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912455598217) (lf 109963377180726) (lf 114912455598217) (lf 114912455598217)) (node (lf 13724904574675183108148) (lf 7674638245168773726220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 85770363469852) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 10402881654) (lf 14430150867) (lf 14430150867)) (node (lf 3260709) (lf 13153894456) (lf 3260709) (lf 3260709))) (node (node (lf 7896026202252887867526) (lf 7379454313390888255504) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 98967321215016) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 11007123492) (lf 6241820701) (lf 6241820701)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p31962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e42588170c8d0af613582bc8e5b1cb43e946e19092210234ac6950dc1025635886ce8127024c0008094a1b7126c01884b4a1b31ac437150d7862a1b3a86ac7630edd41fe18884548f9f41fc3e750d384c61a5c15247458e8a030a868c3570545433e1a9813a9047011c08647b190361a9a3c7c8230f1d1e2e1f983d90f621e2a866c59f037d432e81b87d8a19320143c650c7868214d408350c58fae206a861c3590545430603d9040a17f10043c548238f7e208c3524efb805e00ac77d46938d2616a426650bda166017441080910e8320143a04413843601ac05b4411882211242094f85807e057484c4f6584c23d923c5c2630d16018c15244d1894a13423adc26302fa08241f982a503be1e2c26ac82f0eb50fbe03a84d487d70a240dd820187de110c1f541fd8402005c0fe4f59a17a42fc7ac82dd1f0942fe17082e91ea542f675b8eaf05be3aa285dc26900920a5285cc4770c2e1d7285bc181037942d600e80ef20111e5e4188796a1671a2435450b1860a0da2857c67f053942b60628102a157121c20550a98cc6009a853c18103f540061b4870f2001429606d8b68a1471efc41150a18aba356a13ec261006a0ca413e509f8302070a84ec1b907d1426e0628134a13303140834189845606242f950978c4a07fa84ac85b0f7b10fc3e687bc880f101c42a87af908e1eba123c229048d424e0628104a12308bc11481048b03160437a4837909620da847c0c502654236136830b004d1b861fa82a486f30de4370508b893a019c266483b905e20ea844c3c108a9421e2238453068d4216135869b0cc9420e373873a8b2f165c83c5081811e1dee3bd907f90961cf240fc81f0f4321143d0507d8d4e0a8c83dc6e710351e76424879c8fdf211c3f750798946140402284c4a0ef11d42485075901218b2839c45d092512ce24d84b28faf21243eb50718bca17c429c506f84c209f2832c3830dc5401e24d866b09d212ca7cec74d0ef93d961ea866d007209fa3d8c42b0f0a21243d8410d830206fa084c109001a043279ac489200d1d763ae862c9e13089423e81d1049d3c161128481023e09426f5c62f0ebb1254392c80f10221f2212cc22b04b1071e2fb86288383181438a40bb8382003c0e340b98176002c05c44d9809e130209cc0090e4a1c8a041c62f0e360206427880680ff211c3ae400580b2016c02e8057027a020c03f8081029613647878f3d1ee63d9402a837304d637ac341869b1f3a001409c82b6950719b413e41398272079c54186db152500167cd800500020bbc8398f549bd701547cd826b000a000415d82ef1eaa3e84336868720e113660a5813d00b2016c02b8055094a3c246f58f051e6a3cdc1b9869d0272136481c8625091209623c1c4a50f053c26252814b029a04f402d805700aa41d48328f751e223d9c784869d20de40e2784d0771e120dec7b4507786ea0dcc7895075829605340408083027a016c02b8055000a00048328f751e223d9c1b9826b0d3a0aec7d182ef0d0a3d5c839c66d20e31aa440e87250ef609f418a83b2a0df04e40fb84d8a0db1a14355506b87921152834c3c10819419e02781c2a0cb0154269c4a509a5418e27b9050a0c3128c1348051004d417e296856ea0bb416c354475790961d5a396c72d1079375e6eb85f2a0b7415440e50598cfe01442615057900a1f4a82ac84b0ef5134e2db84f709a51e0e2db84f709ad1cc60c1845486e31cc43c140cd845e03321b5c37106d61152829c4a509a5414625284d4a09f1a64823c69d0709410625290468eef40ac6e447398eee18bc39c88128edb41043b6504d8da20e22825c8070c5d400e33e86ce8fcf400c3f350498d621b7a823c69d09a90afe13582bea08b0c241d48388a08711ac122504190a2201a81fc1b7034e009a122c607048940f625284d8a077129434e84d8a07309ac34e82be8fa31f443a6c8450e991f8e42887e2904f211441347ab8e721eaa81bc84b0f9d001e00380010ce21b042598827108a1f423f8c8510fe140d63b188088e6b1cd43f34795909a1e523fbc8110fed1cce39987f4a05308a481450338fa620143c050318c1214f23b4c60b0ed140a63069028a05f001c000866b096640b635487cf10962072815c22b045e04ca814c46f048d409e1848384a04b195432d86de8c97192432586de882b1054227838ca04703fc123502184da09bc22a501f86120d32635ca45074231aa80ec46d0d9a1c5280dc2c91ebd406639a875302ad405e3e18763909a1d8a80ac28308ca0d1a0c4c18904b11ea642687a890df129c25485f290db21bc4368026a02715e42ca50118af216ba807c3c1201b0c242328454a017119c0d6849893e3047c4f85009848e090c23381c2a00f08ac0f38258a00b1de4373c8490f091b9637286530dcd04de09b80150271205642d84910f971ce43e547218e4220543235001a0021c6a801c83110ad400642b879b90621e6a3ccc8510f313ffe0c0802684b708ac12d4ffd85120bf27fdc7c11ff321443b64ff790b21dd64088774909f21444274ff588ca0d227f9c6471036212440a4ff1892a3fbe42788510f811da6114810108d6091a39bc7370ed13fb6309862e848b08a40d78244893308a41224497893210bc24b4633844617ec22e82368c63089430b8477049d173e31985cf0c613fae20f8473092d) (ReplayFast.packedGroup 6 0x1a24273802f234b19b42da51a38062024282ec66d0d0a41748bc50f78cda43da8d0d0a3108f00ac02b8846a33f16dc2798830a33b014426245b5a146023a2d8c5b50b6217ca400c4f11001466e3359196a33319fc27e8801809620028cbc4b5096617f42bc91958a421f743dc5193863e0e923ffc6910ffd463e1eb918ea32319e425951898d2200ac09f9188a31f19dc13f46b78b922a42285c50b0d6d46361e0840ea3171a44151518986c6461e0479185a1060a8a8c1c69d0575460603680b6a2ff138c353517d8a2e30628bdd02d09653d56034815d018a3d52541c06902ba2a0a8bcc035063e41ba8bbc03b07aa09fa8bac06307e643928b9c5b7223945ae01e84df22d609fa8a9d153103945c61e08487081d207e1d2881f0d5545be232901ea2db0b3c1ab8beaa2d7415440e90b2a2d31a7439151678d16452a8b2d05d0fc1458e15e82bb0536403c14c516183961c7a8afc67f053145760218294a2b73d948acc66d20b9455e82a881d0d49455603682f30161454e82a827ea2a306b48a7c467229b182c24c514b807a19b4353881d206e4154259906f0a220c547c251498cda1aa2887c03d096a09fc2c5910ea26b1a2c89a51478d160b541514f558d2e019c37390dd0545212e1c0884a8b3b207481b855d200d16662ce859886773d5478340c786761ad406351458c5a450e3d38808a0cf0604833514187820f9289fc3c90b0144f61888664818f031c18947d18ce202f401b832301ca1f4425946ad859e1ab2890c515200d3d568908f54a2771d8c3195139888a091a861c063218544de40e86a2a26b41ec88346ad8d5a441a890c4fb224144ce40d90b2a263208435546ad8dce1ab2897c1a9031544b633486a8a17b00dc85e512b8cea12d2894c1d70999449e1ab82a29eab3d547ab51258786062a891c2f300da2132890cf071eae44747aa46ad90361aae35686350d55447e0be8033017a04e288ec06f20a5446e28680cca23338bc2f94415890e105283dd07b21f9442e87e866b0076207481b84b4a20f01841ab868b054543f633586a6a1a31a6426b50c986320f4439450bd8a2e401a7aac5431ea941f633d84c2a047039c01350098a2e00dc335902d200d3c6e0358a83843602ca428c5430a823c6a426c37510971a6c15d48498cd642ca419c6670d4920c634e84d6905f17ec316481989ce42f2408c2292011203e345907c900b199c88548038d16441a400c4a322310d4603983508ffb015c87e47fb80b643423f4c06721911a4e24e86928fc309845414237844608da128c22504a11f36305902284f7098413d428184c20a0213fc26104fd08e611182388477088c11d4233844608ca11ac223046912de24d84b6849f0894127424d844a0932266c49d09990a8e13182a28e3b1c3c38e47198e1e1c6238bc70f0e2d1c6e387871a8ed71f343b547558f9a1d523dfc811101d1d7e408875e8e5f1efc39747b38f7e1eca3d2c7bf0f491d0e3df87428e57201439547db900a1f6a3a7c8050e9d030e41880c28fbb20c43f0479190621e423a9c8310ea51e9e42687a68e5321343944745909a1d123ddc84d0fb91ede42887b68f5b21443d643bf905e0efa3a5c84b0e951c7e424871e8de720cc37946479032191a2efc8030bbd1ee640085de8f6f1fec2ef47a78ffa177a2bec7e90af910fe3dd843e8e8f1ee421f47298f6e10fa1dfc7a7077d030e3a380c280131ca400447278e4e002238fc71f00111cae39580088e5f1cbc004479d84521e72869c06721a50fbe25283eea15f09a4857427d8ce609f2782c6211e093d9616f8f6489b3128c26c44d380f2134a3c1c0790f05062e116818a862709b418942bb84d60aea15cc26b0571143e253850e848308a412042438452090a124c22904910a76134829c853709a414d429784d20a5a14cc26905310ade13582b68983128c26044c78946131a26bc4a509ad0f2e13783ca8b1312a42c4429584d20a5212bc22b04ad0976115825c84ab08ac12a44c38946130a25fc4a3097d40e603d9038a0b3128c82c501d8c12407288cc52f0985445e227844b081944560f0802686a30bcc0b180b4854b1a2c131910505490d2e1a5844506a1210634e84fb20a11c8e27a90508c8b207440d884b10921c8c42080090c8a1c3283ec2cf20f9444e03791118d32414240bc67b102d403e243900ea21f0f340e1510d901218aa885c2e50d4d430e16990c2a0fb098c1ac907ca2130114280841281071854041478b85a61e2a883c2d30d2a441683d86a8a16b182c85a510390121fb642687eca203405c247503b80f640ea87fc1850be512d624d84b4a1cb098c15250c384c61a2c8724847827e023a3ffc26321851fd62ef87f5108e1ffa87ec68b21a143ee03a903ca1f319ac87bc6850d4d43d60a5808ea1e719a485950a38e86428c35350f1a1461d0a877d083011516662cc85f28eb7018c3ad482590962092422c6750b1e1bfa3a8c8490ea120b6422882ca1c70c8c338851b21c543b63c283a4a1d7087402080b6a1d30c8c28d80e48f6b21443da843ea1a3098c16690d0a1cf087402080b2898b128c262479d8c0e090a3c2c79d0f091d664248758a1cb0fcc15248178946012c40b469584c61a52871c6af0d8143860be81dea1bf195c32c8026a1bb0d4c09a50c9893a100434990d321921f6a40bc5350985)) (q (ReplayFast.packedGroup 6 0x14f4251802704d60e1471d927d06c604ec6e447db888e114c1a685f1045a1794117822b0fb6395c6d5891d1c520ca46c7853d0946009c1358659119638ec94282c10fca09f472887790d2e019c37382a306a604ec08f8dc8a50b09ac71d88e7059239526c7ce29065208b4117891b0a32146c7298e4f0946009c13586511c76130c27f8d8f05f60b1c473491d9b56395c2238453069a17c411682290bca08bc13490611156009c29e8e4f0582129428d8671006e394448e88bb01ae21c494a897f096602b43ea8d8f0e864a1294ac4df1ca94a4e71e83571b994a3e6d48d9f1b4e0d5c190927c915708b4117928e8fb71f6c2238453069a22ac2f8822d0bca08bc94683210646369c1349061004e14f4327829905824a4c7428990a5270c8c2528db1045e08b41908da720c236bc6d4929300ce1a5c4848d81006213848c352938cba195c832c453089a41928c3c22f045604ec8158353027a461a948d083011d4a3e14c82690c9e009a946c44708a60d34116822f12424a2e4928026a51311dc249491b845a08bc48d891d004d3a1674285190a2a36ba742cdb30a3639b2466c22b123a233408f8dcd0a36367a6bdcd7b05b60b3c7134d7b9c620b0c721463b8c761a92484c16520551f6e116822f1b6e1f6c01382691c660c7c2238453069a24823f2d05109ea0bea3edc44708a60d344558e451b6e1b44117822b094612947388e7d006e1a5c03387db1c660c7c33c82c320de1f943bc47db8c9e0a643ed8e8a8fcb1b9c89382a3219e37523edc2c11c8a129473e80670d2e128c73880371af6114c1108229089a137c33582ff1d0a415c3ed84b5096642f426685fd0a2615e430c87a70fca15540878357070622bc06f89089d0b019c34b822f04561e344109107054645fc6ea83531d0a4a060b28130915717c411685e5045e09ac01384a3094a193c29e92811b6e39c473e8037115638cc14c82c105e23664745814b09da4a1e02e8689236922ae2518e71006e08a418f891d11560364433ce8b10ce129473e84a31ce2137c16d87e1123223a43c080ad0e823664942c05d011d4a06940927ea5070b6c8b252818642249293fc64f094a128c93f8323124949fe11682291b5e36c46d3867105320b041788dad1b0236d401884ed00ba1a24353881d104240dc3a084b50122162c102820d037e368293ec22d045e24244828026a4f70c846d35279827a40aa93bc22f045a41846d78043009a36046d084ed2216163c6dd5275845e08ac04983f9027a04cc6cf51bd8d3a01ec8de527381be08e2938c2a705fd49be136826b070549b62fd91e8a4d740a4023923483eb07bc0fa8026a4d3185438782230bf61e9a933c30f07113fce2fc921e8d771af435d8ff2a4b30c1408a9258a4cb122431281f704b1498e30886151a7149862fd8fe8a4bf12240f38254a4bb18940f48256a4b718940f48258a4b30e5424186db2001495e24481f304a949562fd8fe924a740d431652518ac6184c927c5fb1fd2493681a862ea497044c2b182510eda173a924c0ff049110ce12883338eda18b2197c33308660cba7f4c46301ae08e27f3c6150c2e2f0a76fcfe71dbe13847f44ff39fe61a9a923c3ad02f148d6306923487170eb41c55245835a0802920c45b07264902921c60d20150e2e15482f6870f0e2c2258386a457119c9155241860a0cc291fc5790f6d48f61538410a32b17f48ca523b854e48e688b8384a46f03e4814523588de1262919c0f9048548c62c3818aa45f1214311871aa45b033c195522b835a0902826c67d053110c6087904c880710c420152298cfa0a5a913c297244b19f438a522388de0912910c18d0b25487e2838520a43b1ae438a521b856642aa90cc4790e31485e2119076a42b21643df92138ab618a22d7c7f70b5d48462b6817aa41f141c3db520d81e603a4013520b875e0a0c17b52098cf61312903c1c908214816156840a8a3b141c28e5203909e1c6a900c583031547fe33e829aa3fb0a0c1f351fb81ee40a28fcc5070aa947de0c68200a3eb06cc1f451f380e6009a8f8c7bf0c5147be07d834c8e3b1c3c38583bb0e3947b630f850723cd47ae36d871aa3d3065411b51e78e361f9c2aa51e587da113c1a450958372126238ed0950e39478e3858718a3c3117c2fe80df033a08ea8efc12b07111fde3fb8858a3bb03dc12351db809e41f28ecc04d0529475e0e4840ea3ab0a9c1c1517780f2414a3a3c67922f10ffe10b90a687f3015c0a2808a863b08348bb877b01250c5e130849d0e7a1cec82a86e70fae41bc86984cd063a0c5c1ff83f903b61d1c09c850901853ffe0388ffea3a7054404951d18d2e0a8a8e7d179029642021e5c18307954736017814b210246ba002c091000a024a8e5c68b229147260478741104242ca8e3c075222144ae2c7912a8f731d04410917e8e6b40dc02d8263006219ac09c84b5096614242fe85550e6a1ee2425c0731095471634586a886c319b4017868b00ae1cf439d90550dce1f8413f87fd228e43941dd845f06ba0d843da87930661470e27786aaa33b19fc8ce51c185b219dc1ed808b0ef609fa887c679221d46fe0bc8108a37b19fc0289162a377156c57351b9809613028dbc031236b023c8d9c741104243f28d8c66d216546be3369178a35b19fc02884c6a35744c404951a9811e44c63a09130a34f) (ReplayFast.packedGroup 6 0x111c229834d029614ec3d1805d000e063c6e987e506a60e0472182cd0d2e0a8c8c3878709c24154737827d0181063e02e866705ce139c8e4400780ba12740a58323005202f43ed80071cde01440278e311bce098416c827d0ef21df43c0871f0e9a1d04070818f0115001e0a584e1000d1f6e33382e709ce1a248d047a380521e8c0a583231cf60b9c3ed873d0f3e0e941a98829009e378c3f28dcf1c560fe2414c5f10bca14f43e88e688fb7199c2f8822d0bd617942f7822f206e415413e911920c239a428d84ed09651e8e19185f10bca08bc115869920a2136c278853d0f461f6c09d83810fa21f3e7378e3d05ce1f3a3edc3231b9a1f4628d8c728f47052c0038e6f05ce1d3e89888468a77052c191807d065200a42238453069a17c42f2853b0f4614647428e8300a20b9c7ab8261235e1de43be87810f421d041d283530fca05d46e880570e9e0fe23d1c5f10bca14ec0a5832300fa111c229834d0f451f3e02d868b230d1e9626d84ef238e39ea3d1c17b14211d3e01482291422274443285191d0a0354027871f031e37922dac4b30f9e023a2c6c22f04560e9e1c0813a800f146c3e840038006001c1738e1481830144718400780060ca400380c10956365c3d140c1800e36041918d6f088e114c1a68329089a1f6c1c48e1b005217c411082290bca08bc115853d1b2219c4871851b105220ac58e8b970e9e415c3d284b7026617fc0878353027a03941d380c108ee117431082510ede1d8c3d3858d046d001e2238453069a0ca422687db071217c42f28045008614f472b800702ca3a146394007845e08ac229844d0fb604cc1c4400388a611343ed838906a60ca4223834d045e08ac0018007005216d46db8d81008a010c6d78e571b4e19c41d2906f1bab41543cf4db786460e943cf882520aa438c13e87a38f4601440228d8a8f4736440218e2c8b6b17c42f28db91b360c8c022853d1ce6146c5f180a11421000e229844d0fb60e141c48353065200a40018e570b6a19cc837877d0f420e94229844d24f20e22001c453089a1f6c1c28389065208bc1158003000f04f40994003809a08bc116906106a600a400180071b6e375419183a50f3e1e8c412874121c6022c6f0820d1cbd37566d784e11ba936de117822d20c2023c39e873f206e1e841d283231b5e368461dd12b1b75001e1a98db91ce60c8c74684ed103d000e117822d20c2000c61d8db701261cf439f90370e961e840038db921d239ca003c05900ba001c1d283231b5e36c4338869d09661e0c7424db780b20174117822d20c208ac1028db7000e07ec6f48e339bc638ae1068e609bd301642db80078d5e368c6f983230a36001a6dbcde9041a399261dc05d09b637546db8c3b1cfd375626d8c3b1b6136de19183a50f3e20948718e6918771a741f745b5805217c42f585e50bde395c6d38e35029616d41d2879f0f4620943a090e31c5a013c6ee8867000a022c26d805d1875219e1068e2a8fb71f6c4338dfe9b33185c2194c3b87de44622dac6830d3a38bc718805d0cce139c2da486790ce30ec16c8d9785b6365a61dcc3b0fb6386c72b827d0efa1e8449a822f045604ec6e14c3b90ce0ca43ed8e1b1cae00a46d38d810ce60b6483787790dce30ec6d4805b0ffd30ee6d3867300520b648379055103a1de43ac8db50d0a1a9c26d84ed09ce36bc6d8804f233e20c481c8da11b46168c1f88059040e4382433c8671b492336117822b2501219e2f285f10652011429e844708a60d343ed8e1b0d5e395c117822b10ce2334339827d0efa209c3d090e30d823a1449a92811b9924d61ad814107492336022822f045638b428d8c3b17c60d6c05081311b89219e02288671b3238b2433c04505b624d428d8e6e8fb7386c2f285f1045e08b4830853d065201340218029088e114c1a68867119a36046d087db1b520aec3418db505ce49da3edc2cd0fb5233619188cd1b33146c49acc3b0db631d2466c3231b2239bc1738be690cf0134021822f045a418401482c10512219c19188cd1b2237840a589351c7a0d64348805b074a1e141514935858208bc11690611cbe39bc1068685126a20148788004926b113422884e709de39a473690390d3a24763c1840e919b0c8c114851b0ce2438c58e8c491052415c25984b7033a36142768de690cf0b046da868524ed1f6e117822b06b21a4402d82a30f1a1d0409d8d9f0aa20fe42a28db1040e36cc2698da28653111c229834d045a113411787db065209a4138906111562474013928d10ce0c8c93f8db91b520e141ac893e90cf12942f285f10a7a114c114844d1b6e3a4c7388e7d10ce0e147228359126a037c45748678d1e00dc16082f11b323a2c0a584e100ba46d2194c7db088e114c1a6822d089a08bc19492851cae219c1c2826b2515219e72b822d045e08ac93e927b119a3a4c719835906b600d47228dd504d604c4013813d10cd233693e822f045604ec116822f1b1e09ac01384a3119949ee93e822f045636e41ad813b1b3d395e72b927b1b6d4a1619487db088e114c1a685f1045a11342f2822f0a7a128c013826b070a1f946c7927d1cae4a3c6db4e57863e0c8c7194d8f9b1e0d6c1ab8e469b1f17c42f585e50bde371c1ac8dd68fcb08bc115813a86531f6c2238453069a17c4116844d0bca08bc1158e571b56396c7148d8f0652))) (q (q (ReplayFast.packedGroup 6 0x136c7018453045a111c22885ef045e0ca4251867b20c20d1c15f8d811b16365418f84e3029e364c34c91c702ea218c37a8664857f111c229822f045a00141949061068e038426d8e0304560b9c27784e721c636cc77d8f571cf2098418f91af238e43443bc878102ea37442db874110ca279c05e80571bee45841fc40e1800a08b411780e1057e4184194c32909da13bc73643299b2a13a46c842bf81c20014701822f04560afc6c08d9b1b16365418f82db235e053c3be87a1126a0e946c1835302f604c215fc22d045e0b9c27684ef09ce438c7368db31df63a1c7ab8e7909460c7c8d7877d0f021e843a083a506b23904135919f004e37dc02783291bc9038600284db1c06000c2298447074e0d1c20084ed09ce03846d38daf1b6200bc29691db027636848318d9f1b76015c8e08205040e4682070c4d31c3604ec17380e11c5a0afc6e640e182760b9c22384511b6e14b402783ed01c237746df82bf863e46bc6ea893481c3114c226813b0712052c01582e70452038418f8dc5017a015c1ad874b01be32243228195057d1d2e8208b008c8b037c0c8892f126604e2070c14b00560b9c322874b20aa3a4c6e280bd00ae0d6c0708903120e30dc0c881388c8b052c015873d0f3e0ca449a83a51b82467c6c744d385ce17c42f585e50bde446473f866d235e1a148ab4401874e380c6c08d9b1b161a1433682db22ae46ba1d3c00509b6380c229822d089a08bc83083a71b02366c6c8868509be364c09d8d830712100416082cf23063632200c22f045a09a42528027009a361405e90611b2200dc335849b09a6414c8288d9d1b0e168c34e805f02fa363435284010c890e9e117822d20c209a426d8e0305ce13b42738daf1cd2129401383a70277114c226822f045604ec82383ee874f01346f0814b005639cc2298229089a0e246e680bd00ae0d6c49e8bf5166a24e41448c8b0322065409c82bf8e7a022a002ce03045a08bc6c482e71832418460e802b029630ec15f800500ba023c3a08821074d392e2a88dcc874f386c87c8e08857f30ec6c483a708a61134117822b09ee0afc828869d070a04ec0b84e3380ae01643c18dc0800b00ac117822d20c20b9c73f8e6921f219ac40e8821206e1d0425a80050b1608147428e3298770e9c60c8c3b1b12380c60e8003045e08b48308cd30cd61ac40a5802b0cfa0b9c06090a90d061a2c3718e3f06a60e046e788470e7a1cfc81b87a109660e9428890d699a703047344c3b9b12380c60c8c1d029600ac173805d235130767018e4b1875025633d809498330e9c7018d8905ce334c015814b1d2a306427b8c1d2083410417d4e958d12017486f808f0e82208435386691c6d334e70182e71b4e19b40178cd321c2392e09e902b20c5334e70182e7018236e415f8685027a1a9c87891a6874f380c6c482e721c60e9c8748c3b1b4e19b401791a70e82208435386871c950e9e7018d8919a60e9c2f885e5045e08b466990610a72000c33e82691b12380c87182e7094a009c74a86b10d9e0c5414291c90e7e1e847018a05074a05d41a987e49d2b380c6c490e31d2a334a82ece571be5334e7018d8921c6334c60c91b71bfd334e01582e7045e08ac344805d239a3d5c2a085431c6a37148c3813b0702389a60cc2e70be217ac2f285ef2232473482e805b00ae39fc71f8dcf16bf0c0442547cf9cd2437c71643a78056438c17385f1045a1794117822b20c214e42828b5f1cd239b42a085431ce637341d387ce96bf00ac5af92871cf12d7e134802b045a08a411790bd0a2e40243ea897f18322d7c3448743004e0a24002804d19a606546f14e95a36e1294173822d045e09a48308027009a3a547398de120da00ac40e8821206e1d040028329040a395c93a4e95894a00ac1738e95103a208481b874124ee42f40028329040a395c6fb4e95a1f243f43438e94a4ef08b4117826920c2009c0268de5217a378293ac22d045e37b46fb9061217a37ca8e4c02b000a211c047820500b6016472b8def0b1a37028dbc02b05ce0c7c8d791cd0efa1e0402b80590f421d041d2800506a6081472b87e51b81469e93a808f040a01648d04c3b85ce43a4252822d045e09a483080271b5e00a40268da1187649d419482052343395c6d14c3b8e7a40dc61d50e9845a08bc6d890e10d12017483091b71b5d438e0a8814b1b6543866d38db121bf01748d350a9805643f44108741123b023c02e8e0c857f40ac27b8e0308a61134228838920c628746c7869d123a0afa831c1450296367a749c2db235d025629680949c970b9c6de8e39239a417402d80571d2a392c2c68dd89d1701742664e85845a08a402681be9cfb1ac48424e718cf6365a732c6530d9d395e116822b0b6e07ea722c66b0cda393c0288e289c571a1c3544de9851a0d1a330c22d045e19848544db78cf613f46cbc52d098535be29c86ce942308b411790de8fb71f6c728482b9ca2150472947db9ca6150c6e440038006380a3e8c14f0a2e2842001c0031c2d0ca602c82070115001e05e814101c9000e2238453069a0ca400180071b121f6c0228e090bca17c4022853d06461f42414ce0d09be38523edc0291b0201140218daf1cae369c6da867105b61f843c0905520ae20748908db30a0644446d887a389be42ca29dc4db0d55030634c9062800f369400183290052) (ReplayFast.packedGroup 6 0x1e14134804305e2009c252886d10a2259c1d0891890db1294430822d045e22ac428886c9157114c22681651b860e0c4288e0106ae329a3c2c003000a028c4308e091c060014051800310c220a416080a11b4a144401b8dff063e1d1c3be874d000e1e12432c03d0cf221043a347859212370a050c003000a1e140518861105202842b74785845a08bc3c2864f0ca2009a3c2c22f045a2194013865d00061e1436748a59c6a15446e247859b4a08bc1168865004e12945088003000a028c43088290582380c2298447089a0c541a382f1114a1e1473488ab070a39cc4668e4a914b114c22688a5094a39ec229844d070a3a3446685511ba51e162528453089a23ac1c288cd1b1e24b426f8e3f1b9e39fc8838785126923ae50888ab88a61134452c90907064362432c00308a6111c134865f1875218633d804509fe365a414ce15014600147018453088e20a4134826b068e35ec473887110c20c7c484826b1b5211349378d9f06ae23aa430c229114a19641348da701be035c47d88610ad6414443288f89053246c2238453000a22ac02183471c2a028c701892b1b4a382418f8e930efa1e842818be11052444409d8e1b126a370a495c0431bfd246e00288ab0086385470182db1bfd22ae70a8e03045e08b4013890105ca3812432c4df1c5d21464148e08908340cc25947d1a2b23a4a053c4e309d239a2051c00310a2028c34d904881470014428826b1256380c116822901460b0417887d1014e369c6da8db91b5e36b401e866d09d243e440e903720aa12d413f8f650b160f346d080410389029e701800510a209ac49580a305820bc43e880a71082246c47e48418be2380c00288510bca09ac49585390146111c22982f1068e0b043e880a70006280445540a784d608b411784a50d3a009c05390508fa336cc7368e871d063d5c3a386850cd6455a051ce11000a2144135822d045e028c0218027094a2192051ce03000a214442085f10bca09ac49585390006114c2238347115600a40208a430d3a460c1a989f9029e24f43e880a320a124f67378e2d141e24f46ea8e9293f336d46d784e913f1290e2f885e50a722802507ce6f05b638b2500cc3711d2145c3e880a318d213742748e7a91d3307473448ab845a08bc013864f0cba1b3a420c3151156210447448ab808622aa4edcdb5063e38c2420c9db108223f24fcc2291b4e36d46dc8da10cf20b6c342910b21f2207482a84fb04fe067458349db899230dc48dc31f0a8238d2474cdb3063e3d5a438cc891b5d21967088e0d0a82386a428c8e910ca23a4428800510e2383448bc4f5238d21c670180051c2221c42238453068e21442f885e50a7231ac6d28e091c2a13a448b48fd8be217ac2f285ef1b620c7c88c48e990a2111c2298871068e38440028e03000623f448d8d7b126200d418f89db1d261df43c0874d20ae23a485e929291d3053c33d80451256218c47480ad098614440038dcf008a284439149db9ba60d5c72149319c4e0d5c6e2491b9c0623f42268453070621442238871068e0014114891b0cb22414456831f01be38bc498872320e1246e7088e0311fa053c2268453070621442238871068e0014116822f1256246c63580271af6276c18f8e2d09d238c24edca0901422f6a495c22d045e128c02280269237384470188fd029e1134229838310a2111c4388347000a17c411682290bca08bc29c8c6b004e35ec4fc89db01422faa47ec44d08a60e0c42888711c2200147018db11b52367c6d382c302920d5c252822d045e23f4508802720a223ac056886891fb17c42f280450a7223f450f89fb0ab2029c50e48fd814602845f5855917d921467088a0111fa11342298a01070617c46b7844710e20d1c70880051c061794428892b0a7225fc28b891b141e0c7c63480a30fa1246e521891a92571134229838310a2053c116822f008a2844013865f12561b8c6c74a43863e283e2a18dc4925721a449580ad1af623aa428c22d045e13744bf80451422009c32f86e31b1e241418f8850940335bc223845310e20d1c70880051c06000c2f885e51b02360c29c891709c6137473749179af6053c114891713f2276c050917d1c11276e52189db01be283a4fcc0a70146273c50080df13f1245e6bd814f045a08bc48b80269b0735ec0a7822d045e01140138d83122f245c6ff831f11d202b44314917922e0c7c6ff4d83888e114426d84e3241238c42cf831f1d1e379c1f683db12152196229844d10c936066d48da71b6a0b0c34b8067045e08ac27191cb10361b9c86782a29adf111c2298871068e000c2f885e50946193c32e8d6e99130c7c716497f8a86373247ec5431b3d21c6708822f045a41842f885e50a7209a40028043004e31ac7018da5045e08b41348043004e4184704814f0a2e1374438897f015a23f470082cf1c2931ae2528e0c91d308b411788e711d2009a61dc3470d9d30de6d885411b7130762a08e729833023c84187fe927b464c716493380b643bc3ff492f82e227ea002c0051c29241e1718e629207391c71f85511b8d21961c287e48f3f00ac0188dae8c8b31ac51c4401944628fc15fc393142903967ce80e481c300bc0158da6800b000c229822d088e08bc00280e1057e0e9c830834701290e9e26d9111074e13b42738cd2874f364c26f8d90857f000c07086b1000a)) (q (ReplayFast.packedGroup 6 0x2c02a878501c201cc2a48095024236a471f8e47005615040478e410e8220846db8d808243241c00180e100e6152470b8785012a134c03881db005604846d841db8d16000c02a800b000a241c70b808f0e761d043738821228e076c1ac882b1b6e43f472741db80060154483868b000a023c39d86e721ca1f5c39e8453089a01cc1c28071021e002c03e8e17044208ac73f8dfb1afa127426686190b4a076c09b817b0aae36dc39a8e7289a7000c02a80051caa36d47218e8d0056306204ac003001602542a784d31cf5153e273854e8a931e14001800b1c2e152434a809513b6153c73d469581c2000c03880730f0a015400289070d2a1cfc6d88e3f1bea00ac047873b0dce1d3a39fc907000a000c02a878501c201cc03885490d2a002c6d2810f120e00ac047873d0e761d0437387d710421cfc8798dfc8e7f1a242668619093a155c70b86d1120e088434985a50e7e434c0ed8d7f0e6a1d4239fc9071c2e36dc87e8e3c8a93000c070807100e61e14483873f0a921a5634a8e7a8a931e14070873f000601540058005120e15243c68741011e024c3cf802b005a08144028da08a93241c3c280e1000601c403985491c7e37d43a7d0bf1d01152600180e100e201cc02a800b000a152239fc7a51d06139c73c4549920e385c090802b0a92134c34ace431bf21fa4748454989ce46a2090cdb51b4636a46de84e70fd103863c280e1024239ec6e78e51120e36c470b854f108e1cec37391071c7e1cfc3d0867d0006002c00288490a91153e277854f1cf115266d88dcf1c2e21b473c85490a9f136c2768d6f1cd11526483874e824303843c2800300aa002c00289070242139c34a85490056023c39d873f0e821f5c3d088210a9e015403b8dc10d2637622a7c00300ee385c33e800b000a241c2a185510a9e37c46fd88498d621a6c371835305520a6418a83a48a9f0154349854f1d12002c70b87519b6e39da2a7c9071091152634484e7120e385c1108d711b3e24bc39e873b206e1f5c26685490a9e150c6d98db70f3e466c6d746958006002c70b86950f3e00ac6cf85431b6e36ca34ac00309ce015400289070ea2371c6ec808f0e761b9c34a8dca8ea3139c0018055000a241c047873b0dce113422983830ea238ec72e86951c991d4648391070dca240a31ac66b096504860018055001600144838e171caa36d46e9802b09a6023c39d86e7024237e403b8e4302731a5c3fd41219b6a000c0028e170016134c02a802b120e023c39d87d711f503863c2800300aa00144838e1708a61134115908701c20254047873d0e7641543eb88a5093a21c41a98383056601dc15481211caa38c46da8dd31bf209848e7831f017a04e431a8b8303b21332090c49d000a000c02a890701c2023c39d87510fae1a242668c1d1b8a369c6f680bd024207640ee88f10e3d3076002890721bd229673d8e5111fa1f847174871800621c403e82fb056200144838c1d1b0a437c4524d85a1b2385a60ec00300fa0bec03b800500aa241c0708e170f0a0254047873b0fae37e447dc6931d2102568438003001623ec04a84e709a7276c2728e82812b39ec6d884ef09da39e4734809509a5276e27384e11b6e39ba438c907000a01f40b88a048f0b0014001807d120e01ec03a878505f621c40ba8a0490e301f4001807b0f0a0bec226807508a60e0c02a800b120e385c0508bdb10e2390c7138e3b1b52276c71e4bdb89e239c2438c00300aa21c472d8e8d1c6a36e473989db89da4732438c0e1210e000c02a80051b0a1e343a0808f183a0d8c5ed8d8710e213b44ed4d879caa13b47274d858d221ffc1518d8386c637223c2c00300f601f417f87849b03390c72390f91c7930766e984ed1b9924be4238da48f0b000c03a800500fa241c4978e551b0205d460e87849b0336ac00180751b9201ec71d8055120e385c6c09189183a396a6c0c4db09da35bc727492f8006113403a845300f60e0c002807d120e30746c7892e9adf14b482c4c1d889a000c03a845300f60e0c0508e16920f385c6b78c1d120e0ba41738e4c920f241c72a4c6b809231aa6bdc04d160d35be70b82c1088e11446b7867d160e0cfc026829787d20a5a396c72d108935be6b78c1d983a36226b7cdff05c23852644c217016131ae33e8345053131a62a88e86983b0b047028e1505be0b946ff8c1d1c0530ee2989090986f40ac0ae8163000530760218b0697db150c6e94b07867e4132456c8ad01ae2412521c04b0a5e4242507c453088e08a41178105021201241a44a01808e040a4fdc16b007e02d24fcc22d045e09ac03d8026927b19e401e908120dd24b616384ef0d164692495ca1120a1246e31182508fcb01d43f247a589ca1e9248cc329236a39b2484cffb092523ee72a84e71ca123e65f5811f171523ae4368828919b01ec8c148ab8f86123a3cbc7970f8d21b62a285431cfd20a62f885eb0bca17bc6e88dd70a82373a402c22d045243323c2c22b13ca17c422985eb089a17942f7838913f6047c6e48dd11bae363c2a0807b1b9d19867498dd507490a1e878880481470d6487687fe81431a6486c40058006380c6d281410296370c0348d888007028c00285030006001405188611052111c2298785068e0a14508828704d2198405086c70cca129442889828f0b000c00280a310c220a4701822d045e) (ReplayFast.packedGroup 6 0x2c025804700920c74269854d0b1a153c33586ab0b3b002c40e8821206e41543a084b5011e024c02c82050a92395c6ed45498a92219a2a7ce2d1bc219b473986850d4e207482a8f651cbd1536005804b09a6012402389070a9a38b46f08dcd0cda015c047873d20aa1c4a2a6c00b09a601242ab807d120e08a42a690070a2205e408483150a9e1cf43a0905510421f8487e86871c71153e04780571b8515363ea90370e86207404790fd00ae1a1c6ec4549833209fa269c22b027a05440a3908f1b910c76130800b063a04f40a881470eed0c76130800b03b6028c483831d011e024c02d8059040a395c6f7431d812a098402480470096076c483874110420c74269805b1259134e39e90371c7a377c8958e48863b38b4713866b238909860ed80a3094a02544838e17045a08bc4fc82610a2214d42a6831d0a92023c39e873b206e1b9c2a790071c5a38f413487fd004e01d42694549845a08bc02a805b004e09a4713431d812a076c130854d014612944fc89070a920c722a6ce17045208bc09e815102061534819854e8a93385c29a8511120e1cf43a090371042401c8e58e3c84c3028c25289f903b602544838229045e042c8488315027a09843f087810e820c76047805b1c010986848813d1c2e08bc114810b068a12944fc89071c52389c02d868b011e1cec3a086e710421ff48a390fd04c1076e05184a5012a01f44838e17045208bc0148031005e076c4fc8151024214d40858315068a389c356881f04c3134c1a987e4824338b417f8c6a8147025470b80a3024209840148031005e00b418e85351c110c76114822f02160d147168ddd0cf6167c2634261920e385c114822f063a1674130813d020a30ec081873f062a0d143ea85491ead09862ce831d120e385c390805d011e1cf481b82610e7f144431a869484c3241c02e808f0e7a415481b8e17019e08a4117810b062a0d143f082611eae36dc7164721920e385c114822f1cf214c461d81610216373c18a834500ae38bc047877b0fc1167618e890702a2167439e891c8b3b054406789071c2e17c411485eb0bca17bc117903720aa167470490070a22042c18a83450fc2098488c459d82a2241c70b85f1045217ac2f285ef045e14d40858315068a1f8488c8e3700ba1a2433487b9011d0c7670b89070016012c02380490e420c7428880f50b3a40dc31a8e690d2a38b40a890de8e430124023800b120e0c54079859d20aa1f846ff459d8b3a08b4115873d0fb2023c0488145040a383434484cd0b4640ac0fd8dbf040e37022cec22f0456017402d80571c7e373c1c08130863b0124023804b019e241c1148109027a167439e808f00ba39a46f18e2f0cd60c722cec90720aa16746f08e2d0cda1c4e13f83db1ce9167681b89070cd609846f18e2f063b0c7473042618cd6126c483822100ba1a24047873b0e821f5c41084cd0e9e1c443898d7504c21c82090c9071c2e08a41178e5100ba04840ed808f0e7a1d0481b9055104215342a7810b1c8a42ca2a7c5110a6214d472990071c9d15364838e17062a0d143f08e2883b708a411781da8243017470b8229045e04f409080290062041429a8e4e824304f44838e17045208bc09081051876040c28885351ca60c541a28e4f200e38a43ea854986e21f82090c13d0d1235dc0678907044208a402580491c8a393c714812102120c543f087790f021f5c82b84cd0966141c30c855d233504860258e4f0d12241c70b85311ca6167487e40a3812a385c051813d0242394472d805d0a9a00a42a4454d9cb630ec41545498d1235dc06789071c2e0884114804b0092393c71485411ca614c408483150fc21de43c087d720ae13342a685472335048609e8e170be217ac2f285ef028a054409085491bae3a1c61d800b2055152634489071c2e08a42a4869521220424014804b00920c54716866d22c91526344805d019e241c110822b006243e4335881d103640dc3eb84b3099a14442a685472122466c005908f1ae504864838e17045239fc73c85311876290c0848029009239a418a8e2f21f2416c3f040a3812a241c11480a304d6153c2a48e7f0d0a048487c866b103a208481b8741096a023c049858b00b208146fa8e61041a208c6f14121920e385c116822f1cd2128c0258027024201548d24549819e241c70b8221045208bc02e8689011e1cf439d8741206e41543eb8821099a1cfc6be87510e9e39cc2a485350fc20c54085474f8c321a24335917f0e9e12ca3a8cd7d0c321a2406789070442012c0248e731c6a19ac8c8917f0e9f141c8cb473f920e385c2a8854121f2437c39f804b00921f3a39fc695045208bc26981050216058439ac3451ead1a5629885351cd9153e13589071c2e08b4114822f005200c40178549024215442698073004e128c3e78345021614c42a08e6c824317c411485eb0bca17bc1179119024239a22a4c229045e39cc0908e3489a708a41178dcd024237120edc02903b503860b0902a81470254229844d070a028c7288e5b0aa203846e441db806200bc7278e29024314d41a2810a81c308ac4158161026d028e07080951c36016c4838e17045208bc3ff880f01461e3433583150e82023c014810b0a6214d44748e6c81c302544838e17045208bc71f8e4721be389c1a28049021614c42a08e40812b241c70b8003000a)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c15f47d98ab63fca3eac61f24b11f3e23091e88f9b11948fe47b985c2437a388c04b218d1bce03091268afb12842be42278e221bca061c22701851d161138744877f099c1df478b84121e2a39fc4630e7d1aae31186aa8be311fc2f841db80de076a3d2c03d23211e7e03391d08f1b00ec89543ff80d60ffa3c2c46b23b91e0e30390948ef701e48cf4777859e441a349c0650d251d6611487cc854b19f41524751894a27e23a7c05122bd1d2e03d88308e870144857473f8c0249ca39ac601220249ca390c6010926405c9394713848e49ac08346dd8932091c062903e8d8f06dc12446ad87824272355c4850e311a5615390aa8be3186c8f145eb88b60e8424745df8bfe3fa22dcc6231ff2213c12783f70e310ca630083288b3b1854316454f83a218c22a6c611105d152620e84968a6718740e9824e8a5318b4269c0810e31132624391d48957141c2fe85de889b079c244840a874f113c221828306910d861c28389018a47ca19dc60b048d0ca606c8238863b01b417980b485f7010c17a8b06854b01241a2829c854714a429985f2852f1abc36e426180b6451a0edc4f913f504ee81b9055221d048601e8679096903860358181042e07fa053c3db04fd027670b8003067e19f422384511af60a5a04dd1050545022e1f982a480070984001806f09f60274495400585f202d2001c08b1b12000c0028e0d1c22150c61b8dc2800b000c04e8e150136241c70b8453088e1134228822b00da01a41c1813b000a38fc73c8dcf220e0d5c0a4878903b61e8405383a50cf641e440b831511fa167c1f4829c800b01a46e1890701363854001813b089a01b42298069070601ac02a809d1c2e08a4117822b05f623e40ed8099000a052440b8103020a048473683150a223d5c33580e085f712744838e1709be138c7368e411bee19ec83c881704c6441c2cf8db30f0e447c6f241db91f202644f88a1c827701a43ed4003813a385404d8e1708a6113443082fb03b6000c036806907060c7409d8e02863b01a46e1413b80da2144700916d06ae026450e409b84c21404281809d013639ec741813b0a8630dc6e9413b80d22fb204ec00b007e000a04dc90701360d8404e4121845208bc090409d920e385c114822f013a04861a28102813b000c002809c8137241c0908003000a026c04ec09d1409048626d89071c2e08a42f585ef045e0d840818105062a14443638121063a01a403585b9067619b4070813b1cd10c76114822f020a14440818315045a28441d38027065219ac070888120560c72194c88120560ca21d3d02b074d038601e80e0824338a4727803d02410e9e135906511d620a46348e7886c302b404d822d045e240447f8026865339b40a48dcc863b3d5c0a48dc485f705ac61d426181163622110c03d0cf241ba0edc13d1876001209dc97f1cd904864838e17045208bc08281030a220c541a28e290cf20386259903320dd028e05189bf032e2752051c19d033226e204ac7790eb2077a045c07d120e385c2298229089a025405184db102e361c70a84e709de13b419486951cd203840058029008e01241d38de11c5a39cc09d83890cda373402b814506b61d2c090808b12661cf439d8e3d20aa1d6434e8831207209fc3c185a307e206440ef8df282430814103905c81c312944838e17045208bc4fc8c3b021638f40b08315068a1a2c6e68e2d0ff600bc80287e08147385404a807d1c2e08a411780a3094a076c0708029006200bc4fc86950242042c18e873481c3076c05180951c2e098411082fb01c2088425284c913f2012c6698e6c85f702540518261094a241c17d89f90096011c024854e85f7025405181db04c208844838e17045a08bc17d9061063a3d5c7438e531c8219b42a442fb9c7a134c02d8e4f1b9a051417d808e863b19ec40042fb9c9e363c2a642219c2e1a540678907044208a4117800b00aa01ec03a810b21220bec1a2813d17b638b40478d791c7a0d846e6426183b6028c04a89071c2e114c114844d045e12ac18e82610016015403a838305f614c40508c3b021604f418a8345011e24f471489310a990bee729859d1c81098618e81db0146025470b826101c30384720805b05f50386229844d014203841c142fb8d160bea2cecdd1028a4a443fe42fb920e385c229844d0142461c1c14261863a19ac25581db0146129404a807d120e114c226838504c238ec7298e5b00b6167402482fb09ee04ec6c18bea8b3b385c2988907045a08a41178c3b004e042c09e8269062a24f4714426189a6363c13080570a9a16360a2808e8a9b1cec3a086e71042451c6c042619b8e09842a4c05b101d134e03e810f2056098409e81610d0a390402d8918863b076c05184a5012a01ec4fc80470a9a04f47018145063a40ac6df431d8b1a04f425289f900921a7403d866b120e051413084d30d0a2074410910b20aa1d042a4809120560c722c6c07b0b1a030472981451ba1153648380a3094a27e404a8047009219ac2ce807b03b601f470b82290a9a1cf481b90550e7e17c42c680c11eae1f8418a91be8be301ec25289f9009201f4229844d0be20e2418088cc8be3043c269454d894a27e402380490cd6167434e807b011e015c18e858d09a743e4130431d80ae38cc6e842618be217ac2f285ef1bae038474341db8146025448381db04c2) (ReplayFast.packedGroup 6 0xf0c6b947678ece35d422e901d026e1f341e089f1092a1f0c3b183291ab51d9e6e886b9203a04dc1418d270c0203643b391f71be137461cc813708ca1c54302828308ca1f341008d7107860d3c6b9c047037d241e80b849291d304540ab48238d7223a23eec5ff10450ed630f91e6826f04dc1da8399120e34ec702900f071e119480e87dd18d3183481483410e29241e63483a7120e304a634c30908ca0f0424383e71ae60cfc0e04907959631a46098465201e179490e8906876b0ed409b4bbf8bfe1174411c197046d04de2328137104623ae80785e5243a000a411c13d026e208c1cc8bbf11d6304c5658dd119f12efe1848de313f301a40368382920715c47ba4823826e112424584870732208c475c3a711d63dba411c13d18262b2c67c8823177d0e6604e8d3a866f07ac90d413788ca0e6409b8d3b1ede380c04e8903078211541f383e913f20a3419b81c1081e40a408649f988ca115419c83e6826f0e647b781371a762b9c48ec429186104de1cc8f6f1206122409e809d19422efc08881369207240c04e83a692070e646098ca119f2240c4fc4399923a304c1cc8ca09bf70adc7e14df98706008473e4df788ca0a344bf4df58cae197436f4df3827e3bc26f8c0d90469208e04381d108423ce44118eae9bdf17a407680cc9bdb0b8c17382cd1f9131a62108cf88b0b16146344de7a02a290a6f1c4651bb2378a6f2c4df1db52be62428af89bc737a40584de188ca06d407e82409bbf213c2f84ddd8bce09626edcf611e160d8c7bc4dd9807e02c26ebcea11dc6053478e4dd59d423a6c0a18ed092070a7c48182e91eed374e01f80b29ba3021c2108eae9b57187424285f103ba36aa6e1cdc305ba0b447a74dc39d560b1475443e187c211521dac13d0769208e232806b01620a344114d8d88ca0a340da83e49b0f01ac0ff4af986120e0c813810f0da22be448d4cab80da0af2603c04104012be67fb922e957f07cc9024a8f891640324bfc0fd068d24f60fb840e91e3181c47849338c463c22417c473083e124a411c04107c90e9e1d38429083e301a1d3cabf083a2a3a04ed243013a23e46b6809d074e11e424a882f0f850e9e22e845b1645027604e838f1aea23ac4118b7d06121ae4366845d202a356c06783290c021d9a04ecd8d203a11a409e893d0612027414187cd075211241e283a7068e1b2c36281052126008493390850705027649e901d08d235b449983c1201e0f9c2f2921d013924f680e8d6d12fe0a0c100818d03662f2423c84950f861d8c49e8dc316f925fe80e8d6d12662f2423483c107ce407423c84950f821f0c7fc8763195625fc6c386b90672027422a848915f1361e23483c107d2063438a85f5046e2df2499c933179311745be493388f212543e187631b0e24cc20e87dc95f32f241948af89b8717fc11b4d87969611746c347dd9b862df23b3c7dd0ecd0cc635c83309b9f044c6c94dcd8f2e49026e5cd810651372686a83289b8f0a241f24dc5851208026e0c6b9065a09c41f34dbf8d921c5263cc18d036608dc11985ff01ae31e2417c7950ec611a447c8c8316fa370406b8dbf036620ba6e1c45d1a2e356c23991010651370664185df1ac536fe30486051b7d20be38a82010d7220ba6dfc45d127a0ca42ef8c709b7b11741944dbb8c3e47aa6dcc30f08a936d6452885a9b6712546d8c7c11b5f3fe43104dad88ee18826d5cff7049d36a68eb824e9b4f1d8c1d08da29b4b09c41004da38f8612526d0c26f183910c691784311235367e06786b922dd36761868454851f119414783e692ff188c4bf4d9b83ca44526cbc069016930660808c188ac315846a44d95a45a09226c9d0190ee504de09b8f0a9b2312041284d8f845a0f0c8064cd3825e334a6c6c28d036208026c5c1b52491362617c806d0601361e5a583291a0932ae59983291955361659982a1161d360e0d281b5004d360680b84949aff3fec24a4d7d88ce42726bdcffb04a135e63e08d779ff23c126bac39b197535ce1f483e71d0a11526b8c44f088a0f9a669c12d004d32560d1802698d30f1437a472d8e5a1e3262bc02d041a30ee1748818986f0f9c1f4804d05311d7e108875f0f912a8662b841f1541308e573841f1a2d26a64d689a90cc930761e180268fbb1f744744c198c1609225f9cc6b07d92fb6154812f070d2fae0d2802694870e14521838897b7408489e845496e311dc2398bb493e311d44f84a4380e60af2508c2470932011c84c49fba02e125a4fcc2a107323d824f8c4731929276e0a68eee937f0f1422a497f8222094249ecb710652353a418c83107d924ce6118329161d24c64848f08925f3fec247492d8096131a495c01d03fd24761d1839b17e5246630582470a623dd2481cead1ec223f603682b691f7032c18946218226188412848f98742320a411c465071e0e6c4758cbb0506208a478c1b9049123ae1d18c308dbb181c36e48e98aba487a452c7cb092521c62358101203d21b624484548f07119c3c1486783ba187412748618852125a428c665056a1032424c28b0cc9211e1e087cc9063113c1a7482f84e20cba415c3b907d120a6233849890470c241a4481f85b2473a041c70f01052016309924a90030b6c8e647fd8cf245aa3fdc68922fd1fa627490088fcb13a489a400d801a42d23edc6112021029e33b80a6857f)) (q (ReplayFast.packedGroup 6 0x416410048698c2e1ce412648639e1621a41c988629e170e841cd89049df703d40134ee3878644ba76dca7b028a052475a49e793ce0e747484c95808e32525c2c46523c912fe33d84be925b19ec4964391970a0e4274cc14502823a62761cec31db63bcc09f8eb49db7050c0a38e989da301bc02180b49d8b1db41274ec39e223b840a68e9e94f73c2c53d8f748667185c199824e9d8311dc6bd4ebf98a228bc92a8b429d5b1844316476780c6022a170cead1b863afc16482e10ecd3afe76082d51f753ab67568ebf058a0b743b34ebf9f920b1c76a4ead9f823ef41688ec290631194025804f10613aae7558ef302963ad2755c14f02a23a624edcf7513b63ab2754cea91f863f141748ec49d533aa476982d31d953aa616a82d11fa52e0e1d08b82983b0b147a84b9588ce08a45c4d021183a115219dc0f906750e465c48b9f07222e524f4c9e917260e6c4f349e987260e844f44ea18c2e11dc74dc62f0eda094274ac0c5007e041a748cb89172a0e7c4f74e8f92120942746c4811b313a262f1818a970b3a245c2839317053a261cb839d172510ce30b8477086524ae00a892a8863213c7fc83090756121c2184e878c0e1e12742c73f202e38123d7c0a9248d10163d784049d070eec72b4e8183d60acc2084e7f9b6217aa73dc2a7222e132273cc1dd1ad125fe142897e9cef03f40d582409ceb3bbc756813f1e1539ce09b8d869ce3010c0584e558c3e045472a4e5ba46a068472d925e9cbb182c0d58e5c9cdf078c5914e6d902a17c260cc46b18311b1e303846b01fa1b1a734c5bd1ad123e624388f89cc7398c618453da45242ec3a191d90a79398e1398c829cc30b740ad4e5f819e40a272ec0ff0485396e9358cd29caf0c1422f87289cab1b6c2aa4e53a46a49ac0e14c71821e31c22b0c4870ac137266e486209ca311b422a4131803e00640984e31890a38c2727c3c9081939361d482a7090e2be2725c3a9054e121c8134e1b88f2386a724c5c31ad1391e7fc884f0861372e22e8dca9c8b109448387ce8abb09a413582f88aab141c2ae85549c6735b436d8cba9b8f075c2034db9878e103a500ca010f8135d62f88d689ae7074c1084c798ae23bca1c2c445070931c60e486d10829308e2448d7496e30a9c20a4b598992113c34a4b23878e1a52203c47f0e16101c2f84ae983ce103a565c4850c411026204838295430f1c22a4a019ff217b247ccff9109e36a42278430897712ec340486788c217fc0ce8236908311cc2494431890a10c2381c04103790cbe23e8866826f003c00b80b0813b35cc04e84870782158409b832f0c1a027437ec3c11c850cbe6b9809d090e0f041978561854e1032197c13d026e35cc234809d0782121c1978c71076e3bbc59183998c12390a197c32f020608bc500432f8092011c1f2409d813a40a406792430c1a11a409b83cd027a1c5447c86b9159634ec1608c23092e3e243e187950732144429885351f063dfc2b0867509b60cbc6414399827a1c0a04ec09d026e0e6469d8c231de2320c06b8b7c813b04f409b8d730dfa11a447c809d091608ac5658dc71bae115408190ad0786005412d909704a902766b986fd0916496c04e8b5919f231e469a432f865e00f44204a7b828e3ab237ecd171a7604dc47c83990dfa125c3e08ff917ae0e6457389331ad91c0e2b890a11f051bf65b88aa1083e381453d8e3315d118de38186370df928066dc8a00865b116c1964d2f85de0e3263cc137013a318c23180d708d234f42f888530ec61e5463c85df040234bc13881c10d720cba721c4691be21c52720c3e9009a0f9a500ca0107d138fe02082f6870b0e241c28073211d38f600a800b020d38ee1f3828b0d9d38e63118485049d38de23481c0923712142dc45ed890a246a29ec6030a7a17b42d04e3580d60952719c5b90f8138c62498ffb12652b2e1d383b71edd0e9e1d38cf9159610846094e2f8bce0972716c30f01de446a47cc8f91a7538a6368810f070d0a4e0f9921a836b06d414982009c4f01dc1c34e1b9b6a1c6a70bc26d04d60e1270ac1f303da009a708c2bd00ee0e0a1fec47f0c461aac1fe824e9baf011c02482009b8f113c1878103008e371a638cc31073e320a15ec38907061a6c15e4841908209fa591ce11164603646384dd59baa375c09f81471dfd37366e68e049c23035c8524d8b8c16119c6c54e0d88ce06d46e34aa19542318a704c3f7041d381622d849497d71dc403f82108eb31e0c23382290c1645443ac800d17d535ce65d8d730faa35b25f5cbeb105124f6244893c9c073fbc2f84da98c4612147fc8da89c0312242064dff80f207fa55fc489157d21b61e0886c9bfb08440c692349bf30f9c22a827106060cb2424c1b91afa08041e288489be30f9c33e8c369b8b06c46e24de3860a0caa6e8c06901613626312825c9aeb18940fb825c88f711ec2418d188e6f1cdc42c4d73826e320a3b3cec71d7e0b7c7644203843e170c101413788ca35d409b87670c1a1c543e689ad078609bc18483a91bee11941418d73068d35d63b38137050649143e683c11a7627c46ba8c23092e1f044278cbb1b7635b26b9c0ed06823624013476796fa3744365901d026e04f43b38d7308ca0c2414183a9068e1f341f58449078a424c0828df9208935ce3b38137075211941848283068e0e6414187cd0402) (ReplayFast.packedGroup 6 0x183c4c188a1094e128c49b856b22c214e4067862d10121d8c65488c4926f171445089370b1f163c31788090ec6227c4628bbf133524de01287850cba394a450c5c5111726248b0918890df442c115913710de1824302861322d6201c404884f0ec6222c4508bbf133a36ec49b516ba32e163c317465d8cba193c8b551618ad645828e5c45d0ed5472675a8f83041a3ca28e0c5411f5146fe6dd893ea36f3db47db83631e2d46d607b8346a233185488c51af8fba118c49249a588c61f7244cd06d10ce22624cac4850a6523264ce89950be22582457c6150c222692450c8c91b7622ba445c8a11b76222a1dac4830db604541da5091a45e1c6c30d88da92d304ac61148bb88fe020a45bc8bb116e25a44b6889501b24242885c12b2215373623c83a11b99469e0678176a2c3129c2519160a34b11d424a51a3831a033c11a51a18cba193c23791fb0d9e1c52472c6150c2e2392080c4a70946182c0808538932322042b38990a2c3182c8b0519f9e223fec944519b89ba12942518f8f1f32137c7d151978bea22ec114886ea32717ec22e90a8a323493443351898bf617dc45e5187910215a44c14ed789ce3b5a87ec57921f939ae25284a30a0e12b473587b6a30b1ce47885183873a38128bfc725092545f681a87dc9fc717842d04fdf9fc63f7a8b9c5050b991bfe0cc86fea2df08a4305886ea2db065410848bb8bf617e445d516b8d9e3aaa8b2c48903ce46328b0c0f90a71457e07c88f0a2b30f0489e51478c1603e412451438c1648ca89ec46907d113862708eb6a063129c25186cd01f640c289bc2290c1a21ba80bd017046d39963b18e64a25f0a0c100512b90121eec28e5129821e0932893c4832089447e2b18880a233159c31750d18c2a4862848c197212119ce33990d0a22b122c92d510f8bc21262762c61708fa3b12885c48b04b5137625284a309ba3e342718f9089bb13742748f9a9bcb13b46f250f184ca099c3944e6590122096309862c8ed711e4249458f8ab62642255c76b095512de2c784b68feb13b433587f48d631ac435a83888c83192473243238cd20c8c352881d104a20dc320414780ae051c277808e9d9b1b9c3eb912921c920c64188ecc90cb145c43250db8ce2436a874c5431e2d3f8e16d8fdf05be3f427efcfe305ae3f7a3a8c0510ea246f239bc7371b75428616a868b02a243c2644c06b19110b36166814b00b64614850472d89f205bc768463d8cd61e3439690370c7a44da86dc03721d11fd640e881b104240dc3eb87410d1200c486d90e31d1612cc2bc86190a0e1fd2883c05d005a083404845478a8e1eda881c13d0a2215c287ec507228543e636d8d4a818301ec06050e380b2082c87150b58dd242d287ac8250d7d34e669c86db193d43ce26f878ca1e31a9c87890a0a1df00ac0a6808ea1db1a2c89650e98a3612ca871c4ed2345438686287a28feb40442fe87f4a1bf167c8ce50d78b6e45da86ac4fb22e54346190906ea19f1e3c3bb50cd80c20b3c1ab809aa18f01b402182f101691e8e33587a2a16b0f6439650af942a28141ce8a3e81371a2c04d4409889e1022854c4770c2e37aa47bc1130ac63a82479d0350a991bfe0e88f0908362faa320c6ff0c821b02476c8f311ee105c47650a580560b3487a50a180b60b34047508b8d2e422a84ec03d050136066c08632a12f411c90c4e639cc633b284ad095148a159452450958ad2159c6a044d38c2a134a848d24d0469404e2fb86112026440c315508f83a211f419950878776371a500ca01092d42161e091f4a1031c942e750738bf62782285c6c30a1541c623082369fb3120c2944831906213b42738fd898d311b463447e5859e1f92006c229001936ee2418dba8d5b119c35640a78072029a836c46124d9114e22980030d72111c1a6431780ce0c5a1b0ce1706c11c7623f871ca0cb11fc647505b88ba416a822c615208a18b2831c47908ea11cc64c49858bf217dc4c2506188c608e282ecbb10be22f0a82dc90704713f7630a86170c222f527edc6150c2e27da788c4770a653b8623b90729b2304446c84edb9baa05140a081491d393a5e0a8814f1d2d3b16762862e9d33185c3b087631ff2202412881490c5d39d673a8e991d3e052c770492d8a6a24b253dca7b1db63a7c0a88f10984317e42fb8c2090633f6c2708fdc898320c42604ed38c2a37aa767c45d1bd53b367698ecd09be3b3a785cf0b0b4141462318236a08f47c442c44d389a618ba822d203100d41061ca8c66a0670e6c1d08c42a057112422083e6a03311e46f55009803a003c0834b8384d22e0a803c60d0e29401623c80829dc7375c8494a43889e0f0452148f188ce23c22c1c5831dc53fce1e2858090db08ac436472188c61c827e4c34524893aa66c184989bdb37b47544e91819e32a622e8238970709b41a449e78bf217dc65449e59d2227941d189e693cb2e0c4f24fc59bae42627e0cfc116360e6c58a4fc187420e545954a478bf217dc5234fbda0b213641004a118c1a28427ddc04f04013e767fd8e049ea32d7469580d914813b562f88cf49d93285c512839314813b1e2fd85f90bee2d9a418c051106126262fc85f713111cd6231839d0e693aae23487148a53185429449db9d56276a6f6cded1d920b3c1728ec69d9337b476482cb1da93c762338da107d20f9c1348d829e17))) (q (q (ReplayFast.packedGroup 6 0x1dbe2fb876d95961db444147178c2225322f5c611101225322a0c01d002e245229fc70f0a7e15043d388530e2d0d962fd859c8657361c0078f1a82a70c142408365062a04f41a98cfb07663c1422d829f0ede1dcc7fc87950ea61f0419581530bd609c4162807d05ee30224c1c7691a0d260622e80d71b4e41824bdc46f0c1a06dc92448719a1e17dc44188130f9621c43b48c5890e321c4702897988f2346a438c38f07360e8464b8c590d9a21c24b2c30912c9259e1848937075625961c1901f0c9e0d1a4b0c45d202e472a428cd1b08f2345c2fc85670cab1b6c04145b58e4a1f022cbc47717d6093a1a1c4790a510ce619c834308a913ae280867b20fa165c1514047806213ac02d85b48027031402380128ca7096c22082468c93194c1e086550c9221422c6c3a113f63fa2119c195084a27ec119405780ae16324a7c07520a50fe63bb908307f125362fb862c928f15e430885ac927f078c0f587ee8def19d424d822104fe1bdc35d492782c24262359c92d0e29143e35980c90a1d249627291d28027004c7ff491f80263aa248ac0131e3924460098da0921b004c5c4490180262e5247ac013192923be0098d8291cb004c70a48e38026366a46dc0131cb51d6600987589093004c42448d98026334a46bc01317b51b7600986dc86c3004c1b048c9802639f2428c01310a107d600981f4918b004c81f48bd8026483245cc013211919960098664804f004c01342dd8d16016c33682dd005e22e487288bd0122106c8a991c4917b19b485148b98d1619b416e9104916f05946cb472380de1c8a457c181043216dc6ff8079214e12243bd9069115d22ce17791bc8e5b05448d544b585ea1cb2259c4b3232a12d2457c59f0432419a09dc181042e010409d48a7882e2102451c41f1c61227e0a887b88ce319c401e83212505226665c86db1ad5223e87c8ca6910f05ac6e94885828219820c4c06d05e643aa0c2c1850312110424c48838ac63fb243ac47708ba17ec11c87631d32368a439c425233d08d60cb823487cb113c22283e48cc30b6c18f86608fdf004c0758efa8e33004c07890228caf3ce475782071e45193e009867d1cf913762af8d40894b108c1ce84968947063431941339b763fdc7824025871e23e200dc3a3092d004e00987ef1305004e00d80250b8626dc4d6801309ba173c403884f0266128c4b28431237d128e4bc89b7135a213c25190d0826725e44d689b7004a170c26e85cf100e213c86888130f9604cc251c70b134504ce4db801312f211e44d685cf100e3fe431881c9124a38144b28393073a104449f82a71201004e00988e280430e84702401b935a157c32784a3004a170c00988db094a006c010813309963c3a251c013004a172446c85c311b615e44d685f7136e25e423c85cf100e213c848880911ca189c2a584a324d2235c8b788a28c9f26b42e78807004a17242e18979136e11e47fc8013135a23941288225109e424438788050a9621cc43a85f7247d004e38c80128b1f158c6f540138b1e23144d680250b8622bc2c791890c5a201c427897910121d8c40987cb136e11e438d870f044611743198239092a0634067838f0cae12240f3840f043e463420883b90886113c3de831900260d1c4868867123d004e327801305e20a6a32bc9790f9611e422e8495071e033c111870f1bea195c4648867110644f41dc8449089e1ef41aa8319134617c44888de7124d163e01285c30fde009491a82190c1a26b4252858f0ae6447c8cd8f3f1f523e642d48980903319ac40c4883929e17c44a344a38af2129425184ad0996399c735488186122252435c7ed244248d242fc12b24bd1fbe2e580248fbf1fbc3ef47198b9200922a3c61b0e1e15e42fb8629100e213c3f887190e2e16ac21c8546894f036463c4025804a26b2080c7c1251100964bc89b7094e220423c8615094e009449283a108b638143ae87c90bee1efc2e7899b0b8a461a012c85f07360e8c30a8025094e24fc08088071ff2213c4628df5226e227c4808e4b12ca17c478489a30c4a238a42fc479004a129c42f893f0202204c3e5849508b221ac114889f092e3fac214888311de403c47a48839bea392c4b2486b892e37d44418feb085222cc72588a6820316742e785f70ad2040445e85c5117104062ab81011321217e253901d1322173c4038725909e36ea254c5fb0b3a1c948e54025894e08c4254802512f621ac30a9255122a40744c888b6804b26dc22e8231004a004c25481bf0bf6129c30a84790b3a1d7440488130ec61f2c44c91cb129a217c44792550746080444382831109253622e87dd083e25348ac89608953259c2fd84a3095218142d08825031a262689d880892cf129c4bd886b0c2a17144b3919b24aa15d480e891492db04ac245893786120eac1c448a188b2109424948958916477a437d0350b39197621990b906b64112253c4a710de00948148e530c1a47ec07c865c91171894885486f894e181c2c7d02901f24682253c8c5135a128c25485fb094e16f4457862d10121d8c4bc8633031a18142d044a78462129c25280250026128c0df858f112a25b40cb8f251e4e137c795458f894e26b426e85cf10121d8c22e889f0fba266a253c9ad12f2129c4c185c51116170447286270c5a44dc4048763113e163c81888c5235e266a253c86f0bc2) (ReplayFast.packedGroup 6 0x40a4067840b08e204f42b189ad11961da40888902815f11c424a87c11ff202bc23885d4815f1f1c3a987c1109e122c6f388e88033230413680190dc6122c137822b08aa11b4057813d08ae07ec2eb85fb1162223411c88ad8ec62024441488d8bf622b42b1887788e6184c6f546e3918225d40fd86e310ea237a371c97503f604f42eb826d04d2033c06c80d702861b8c46a414388ba11dc30b9193092a050c6bd46e3919611b443b42458bf611744484019827a175c32f86590032007c44681350dc6407409e8011003e0ecc0818244911b23040fd813d0bae231c4468974918f364c4ba85fb08ba22444c98dcb118d243e22e8d808b73185c31788130f96201c6f5849708b225642dc894291d326bc4a0856311d122c645a9251122522b645880d7121d224623c8ed286531184194488d88f211d44a045d78022007c1c785d71122223408245d784da09a41c7889108da0d1a2eac62111bd09161358eef1bb622b2098c13112ea0e6c4d986150ac6102c244896308e237ac3178459102625543e592431fd6226a098c975081611bc2fb8997048a12246e681310bf2175c2ea84710736125c4b1898d12aa1f0c80e83bb1cae248246ec48b127521de366834e8223205432f8659071e19443318877090e25d44d488df127621f430b8b9508ba23043b490291b26033c0884877891a20541c7887708820ea443e897511be23744b148ed88b2267246ec26f04d2237420e83e711d9237630b81131b3521de238838f11ba25bc43b809d12a211646d94d938ace2632088c9490222364a40ac815075611c41c791fb118225d422e84950f823fe449d8f0511bd380613582691ed23d6c1648faa9beb11743008236902b0eac1d7838f23f623044ba88ff1366117424484711276258c6dd841d1029379e6dd893a9bb31f047fc884f1b9d375619d86ce9ba7185c784490788ba241c5df4dcf8bda38a49174dcd84de09a40dc83ec9217116422d890a9b87213c6d3c6150e3536463e487bf1105307623a875c92b71834121489192ea218c43e41318262250c4ad842511212e0e42787b506aa1c6a4a4c6171b21233e4298dba912713a48bd488d8d9a11b45c141fb8cbe196432886631351008e1358019004609bc0fd8e0103fd218e1d08920889b16d483b42c58e5222aa11ec4611c8904c6098841b082e224a098c88d083e2522057c26f04d202bc23483e6815f25546d3823d058a307409e8269079a113405788cf026209ac008802304de16ec0e1886308821032098c13d0022007c1348c1d047a233c08180230032369c162844d015e04c40fd8489081708a42379020826304f411e826904d609bc20590ab091204c2467ceeb07ae3bc2226cda7027a004478d826b04de369c09e8011003202cc226823d04d242ac098c1311b86044c134823d027a09ac13790ab0262370c08a88ce9b873c341eb8f069b4f0b14134826b05f9218e008801f02064534083423d983a04f4008826d003209bc134801f1dee387c7c48f5d020624546d38f7b10c6115411e8f2d07aa242c1d0894890c709ac7b58489090e04c44318f149b4f007c0088019027a307477b8103122a3e241d982691eba387c136826f090e115411e8f2d07aa2552431c86306ae24a2162c13d183a369c47382c51b860edc17b4dc38022007c081810711ce09ac00c82691b86376448991510846242a6d3c8ff027a0e7c1db8285850a0bda162c26b04d23bac77682c51de1368623b8e7e9b373b0424b4c1d9242035c72f88c085ef09ac1348f531ec60b0c7b7428584d609a460e8f60814b029414282f69b2f157c5224d839baa3b6c74b8ea302963b926bfc563139135068dd8ad891930e24464838299a7156c5294cab8712385c46c4c95802a002c08249099212093a5f5c2f11955177628f85dd0b252f6e23a83931d092e5623b839b1afe3642285c3110a152e26309894c93f717dc19949b7a10212520a9c153205126b631085631b9d15a62b485ce933b17e42b390a89307074c19948e9873623a2438d0471b751dce245812b04a9054e68b8cfb0c26054c3b98c5908b621c407c8d071a3617e42ad901890e333ec3b98c5902a6345c51a85631a36214623c90811c091dce0a98773192e033c68b8cfb01ee1da451a8d070ae2158c2fc8f7511060ea419e880d102630247ab87530f96398400d4153819e345c67d8153146a0e8462c846b0ed2341c2fc888310121eec3ec86b9200d054e1c78153176e1dcc64b848b1a2e33ec4b180f701f204ac8858c591a0e346c12a85e1073a17e42ad8c09200a1b441c48bed088a1c640c084988ee733ec3b9839b072628d407b8c588ee7345c3b98d070bf233ec23a8851146a03dc62c845b1a3618542ad8dea90a31dcc683885119f51dce0678d1719f603e43b48a3518b2346c6e686b908de07044384153819e345c67d8617133a26b451a839b022236443b987530f36055c0a98567130631624d6ccfb1a2e03dc62c80f91a0e26741c985f908b6156c854499d8c1a11bc64b899d135a28d462c8d1b1a2e03e4683855b1a2e03e468385f901ce33ec22d84990c2e11dc4b1862f1d4242a48028813021e0e3c1ce86d10f960e1c60482a90e32247c0d08cc511422b024d6ccfb18b2268e22d8477074236ca4cecd170ed2341c2fc8785146a23dc67d499b872641da4c8c579241d)) (q (ReplayFast.packedGroup 6 0x63c2a18fb304c336dc7d4416185ce0fe47b6814520b243047d0818f0a863ecc2968fa8829315447db40a19f42150c7d440678b6e3d12002c0671f42028475e81611f2e3ebc0a48f17122e3edc1ac8005027a05743308ef8800b05847cb80a11d7a019c7d0804509ea01bc1c78271053e00120a4c0a11d7a019c7d081611f2e3ebc1308fa909ea0b0c1ab8777110a05243c48ef90f42205c1d283211f6509867d7868b0cda0b0c13090cf1e2d09860508ebd00ce3e840b08f97008a13d41c78271053e0be445b416181423af40b08f17062e3ea40b28260862f058478b80a11d7a019c7d082c3062e3edc8e384db10ca3ebc8b38ef8862f058478b80a11d7a0b0c348831710ca3be48a58fae862f13a47d7426182c23c5c01e80a11d7a019c7d082c306363ebc13087e10ef21b9c0fd8285a1aa3d12130c31506420c7c7d98ef90a623a520b0c0671f42028475e806f071e09c414f81611df200fc130813d02923ea427c800484c300f41308fa90fca3eba130c0a11d7a058477c806106ae043c0338fa100de0b0c1c7829f09f20c6c443816b1f6e0e1c3ff8a1d0f0e41543398fb30a62287c2568a210b7e44720b0c0610cf2028475e80671f420b0c18f8747028202f43bc80470dce145c3ff8fa902730c6c7db40a19f5e05847cb867900b6019c7d0868b09da19c409c880f1f660d4c0508fb682c300bc02d80671f420b0c7d7866d0d1605843ff87771f6e3c5c8e384db09e242847d44161805e1e1c37390550f623a4c33984db1df2205c7d9413985861a2c27682610dce1ec2033c0671f5e19b418b81611d7a00bc850828502723ea20b0cfaf062e1a5c4588fa90e3a058218bcfaf0d2e0b0c1c78271053e136c27384e309be3af47d48f971152058402280051d2601a43bc8f170dce1bca0b0cfaf071e09c414f8ef90272136c27384df1d7a3e5c454803f0a5e001464a8e3d2372181c235859f093104e677c866d0d2e019c1618e211c4a231c75e802f0f621b9c09c82611e2e0d4c0b080c5026a01c47a28ecd062e02423d8c66d0f61231e33682c3226622d63738f550eee3c5a458c6970586150c78b8faf0cda1fec38e881b1eaa3be2454c697058605ac0b28ef91e2e0c7c01a86f30f0e41543f08fae911b0ba475e487da2463edc27d850323823e82439c5451e2d218e16f8f5e82773cbc09d881c90bb004c79748338792103a40fc46f200d20562cf892c8fa3003c00581fe8f3305f41fb820903bd1e0634990cb0f191d3602191808e3b0b6c3e84701845a22f422946b7890e0eac93786b68ddb23cc83646e39fbe3d5a35bc48706120e0c159846d0d6e22f41168aa08d6f11b4243830908a6175e83589668bab11743ae455d889244f2137c41712c1097e13781670bee17ec12f8b0b246e280a045c0630115150622c887289bb156c26e42358bfe08d228cc22b151d12de01d84b68a1f0ba487144c189d23792204c4490811115e02d90a487f7106c84343ed8d0a20ca1e9c04119110de6007854086ef11a484243698c1236fa1aec67921390c9e0a98b4c864b14ac287431b89f2444a18bc2c3062d022e169808a85ef186c38e42d7897e1302165c467123d0b1e2248a42850b00d440f425f850a11bc23b81670b92097c3e08a91114228145ff81b9228d097e2e485bd08ee3fe45488533185d059e163825f02ce17dc1428c290ed21e0c60a8c2f17ce2ffc22d8872858f17dc2de8c28850b17ec5884167984217e42fd8b0904be303c23b87830c422fec7fc816684df17e4612425f8bee1adc61441af835e30620bfc4770041059e3e088a0821745fc31640e59aee201a071c46d0d9a47ba05fc46b2369007e6ec9288803317b41ad922e8023197c32c813106f238040578131102a004475c81691dea05bc7d2801f02c63c4c05e82691eb600d4165806107f60b5c70e8e19071e0064238844104be09bc1ae8fb5008e0c944ba84950f6a1f0c19386ed07a61d8c3be877f0f021d3441d80e30e0217fc11b818d02fe0fb442e872a808f00d4072401f8cbe194417b401184d23d6c0578131102a0b2c00c84410cbe1944008801f008e25d40679029015e04c416582691eb6205405f82c706ba0b5c70e8e1908e2042a05fc2691eb600bc09882cb058e0fec05788150032197c3288f1302ce057c7d28ef5050a02fc17bc5110a321b3c7d84285815e04c4789815f20520ddc16b8799102a387470c838f08e20da4494810b82160a143da40bf863602fc072c0e520dd042e09882cb05ae1e641c78471087a0bdc789836906ee24ea023cef5008e1b3c803810a808f05b47d283fb0c12011c38a42f784d23d6c17b83fb8cee3ed21aec31b06ba239c1d6890485ef09a47ad802f058e0c9c17b8faa864f09fc1e98fb485ef1a2c03087790dce43941fd8fb6808f14440b485351d723e4c163804685af02bc40a838f08e211043e082d704d23d6c057865f0ca20bdc4898463064e22d46ea8fb085ef09bc13483e712150b5e24a89748597197c32c826b06f23da2142c45b08ba22a2098c1310aba23fa0fdc0630ffe3edc85f8faa826309ac13482f7050a0b5c1658f4e815f21f400cc97503f60064205847104d602bc1c7839b10c624ec3b4848b1b2626344d988df0bf23a8471480828223406c7b640af803240a4067840b015e116c0888019081604c446e41118032) (q (ReplayFast.packedGroup 6 0x1dc78b8f4504160512022c02f09b600b405a8035008902d67c58f6d05ba3d7c1348fb90cd2022c8668f4500263c5a022cfa11f1601140498077016901167d080451f6e0e3c017807d0602212c78b8543018313f47d44093812a3df417380351f420174344826b005e136c7c580931df200ac0a5808f014f1d0405340939f42024c05acf4504160b9c344802f09b600b427e88151f523ecc1438924812700b40278181004e167c10c80932359029e410912d1f71025601a8fa1005e02547db8375109a0bbc7af84fd1f52150c78b87b9027a053484d8ef8812b00d47d08045805e13f48e0403589e600be016804f1f7219a40228f8b006a025475e80a71ebe00bc8c79055103a02d49048fb307da3edc06090b31f4201ec88840c189ce13bc7d080c11f5102d62cf802c814f437c0164095806a00b47dc8f8b008a19a4027859f031213648ce92091efa14447af8fb306420f5c13d877d20aa209c40e863b0d8100d60168fb91f1619a47b6859f233a3d7c01a808b05ba3d1475e8217012900d6016859f233a3d7c7b68f8b008a3ee401a8ebd09ce00bc7d0918f115e1de47a286e7218500d67b6802d0b3e46747af80051efa013c9048fb31f16011410e80951e8a430c3c3905504fa00d477c81690171025602784c50ca206040358095004d00d6016821d1eda167c8ce8f5f000a3df402792091f6613647c580451f7209f401a8ef9016614bc053403585ea05a47af8ef9006a463a04ac04f09b2024e006810c808b3e2c160802d009e0ba416f82d31d7a3d7c7b6874d0cfe46740d9829a805b02d47d08093012a3d140a88f8b005a3df47d78f2f1f72315c3c58ebd1eda0114891831d1f6e05bc8e04093816a3e847c58faf1e5e136c28080931d7902567c58faf02a20524431809482a30e947d740959f723e2c7d78f2f02923d7c7b29055103a02d47d08095005a3df462b912d1d7a138c0228f1b02de3ea20a4c0b51f423e2c0168f7d1f5e3cbc62b8ebd05ea442205acf8b005a3df47d78f2f1c4613cc05a8f5f11663db47dc878b016f435c7a240b5812a3e2c7d78f2f0cda3d9416f9156812b3e2c0168f7d1f5e3cbc71186890d161a147d08f6d1f6e13cc459877b0e96448c1ba8f5f1e8a168c75e90391eca0164103817d07e20252053c06f1f52138c7d0409385d244c4883405782c601468748fa8808f0b7c8ad4039a1823db2016c0930b46015c7d080471e2e00b403480391ebe19fc0288faf1e5e140483c85bf01423ee405b8669014e0bc47d48f6d09c61fec862908a8127015c7d0802d00723d7c02880471e2e3ebc79785011f72029c7d484e30125029e45b816505e23c6c7c58f6d0f163d12049cfaf01423ee433480571f421a2404986a681430b947c5409380723d7c33f802d20f2162c28080471e2e01a40288f2f103a206c3ab8093053602dc05a9109079a08140ae8f451df205f4019819e81271b9c7d7802d1f7219a401c8f5f0a024164288867f20f2162c02b8fa10d1201440238f171e5e388c16082f11f163db41ec8767116a434c7a28ef907e2086c19181fd1f66094c2754057805a011c78b8faf1e5e1c8c34e8f6d059e1c8c34e8f6d09ea1a0c4a785a30b6e3d143ad8f8a805b00e47af80471e2e3ebc7978e231d7a00b402b80a71f42024c26d84ef233a41647d4859b0a4616c44a740939eda3af47d781490142024c34c8fb682933af47b6805b1f5e0b9c0a440a79d7a015c7b6805b1f5e0b9c797802d09ce029c0a4cfa902a246a2053cfaf1e5e00b401c8f5f02923ecc0c7814b014d05260288db681271a2c02d805106b2203c16686671df23ecc29a8345124d015e7d78f2f005a00e47af80931f66015c7d0818f02a2052c7d480a7a3323be202bcfaf014e3edc34280931f66199c17380471e2e3cbc34e814901421a9c7d488210e82015a053c0931f663ebc17380471e2e3cbc34d8f8b041a029c7d0814901420b0a053c2e709ce1a241439106814313c41f740939f5e0b9c01c8f5f01261d0441080a123863ea2050c53b1add024e7d780391ebe0144797826100af0b9c277815102c2024a01cc0471e2e3ebc797803905b6015c15d8fb30142029c40e40a19d7a3ebc16d831701423e8218bc0051eda3ebc16d869d02920c5c34e838121b10aee75e80051eda3ebc16d803904e20e3c3399055103a02847d0869d029245243428b5f1f6d052626d83ee8143139c8d84057800a3db47d782db00ae415440e80a105763e82050c07322d1015e16d8e930fc219cc77c83151f6614d47c24047808e015c75e84f509fe028202bc04709b605247af8faf05b63cbc01c80570e7a029e82a80a71f710c5e87b8fb6808f05247af80051eda3ebc16d8f2f0072011c7d9867320aa20747d783f9057719b434486a4808f05247af80051eda3ebc7978039062e0d6c7db869b06a60b6c336838f0cf6205c77c8141017a0c7c02385110986002c022830105750c5e0028f6d110a3be418b83f9a1823e8218bc68905b619b440b8fb322ae19ca0a4cfaf1e5e0c5c0168ebd07f219fc0288e2302910c5e33f80511c460c5c75e851702930bc403687510292458a28bcfaf07f33db43bb86e710363ebc7b682cf0d161a941d2c6691f710c5e7d78f2f028a05861068f8a82933e8434d8148828b0b9c0b084db028a3e8427882c38e5a3ea20a2c14500a2) (ReplayFast.packedGroup 6 0x108c39a402d8cbe19643288663135223041b289b280573fe43119207049d008e3048714802704bc096802711ca2c8a002c17d00be1c7a000c0131f2e3ebc00084db09be13a42768fa11f523af400280231efa430425a81108047018c002cfaf00263e5c00084df1f42136c017866b0f1e3ebc0098f97000213b475e84e91f52137c7d080051ebe12d47be831b09b6008c2db8f4503f63db434e90c705e20fbc5f588cd22e21adc8ae40239f5e004c7cb800109da3af426f8fa109b64472002cf8b0002136c0098f971f5e137c7d0802f09da3af4002821b043a3d147978f650ef21b9c8ba8038800b3e2c00084db00263e5c7d784e91f52137c7d0802f09da3af403788871df200147be90c102de3db48738f2f1eca1de43739175016d00167d780131f2e00042768ebd09d23ea426f8fa106363edc26d866b22f2001418f877d1eda1e8434e893507de3c5a000cfaf007e44c40098001005600ec2828fa91f2e3af4018803f1f5e051c78b80750046016c7b6869d0059008e0158013000200ec2828ebd1f163e5c7d7850f1e8a16dc018803f1f52051c78b809121de08141068ef90046217201dc0131f2e00fc7d7866b00763e84344902d00023af401d8fa100ba00fc0098f97006200f40478faf220618d201ecfaf00763e8434480131f2e00fc8d9403b89ee00aa01bd10f04b100b602c806720790006015804700023ecc0168f7d006e3db40028f5f008609a47d7868b007e004c7cb87e9008a1f9477c8fa11e2e057406282a5068a01bc7c290ad0a6e0b2a000cfaf006e3db4345802d1efa00fc01580131f2e19ac35390cd103a206c78b903700d2436c77c8f5502ba03147d084f91f52448400090dd013500de0158faf006e1a240304037806e00fc01580131f2e3ebc335917b0a2201947d485150fd23ecc77c84fb1f42150c78b914b1f0a0d147af40378056004c7cb8037007a3be47af82f118d63ecc01d8515008d00ee01f80131f2e3ebc33580371df200f47af82f118d63ecc353881d005643d435784fb0a063edc7d08fa9109643a2016c03f00263e5c7d7866b00da3ecc0328fa90a2a00b435388930fd2206c014803b007a3be43738f2f1ebe05a417a83d31e8a3e2c861821d22aa3db2016cfaf0d161a140168f6c80db00ac023806d1f6e00ac27d8fa10a863c5c1bd86e480db004c7cb82fb1ebe00fc7d7868500ca3ea43f48ef9229621ca032c5030055018e0508fae807f3ebc01f806280c313ec7d040478a063ea201fcfaf008e00fc7b6404780563ebc7c5887d111900ae7d7802b1d7a011c1748f8a808f3e2c0158ebd00263e5c7d7804710421d042878f451c4a38843fa90d71f41011e0098f971f5e19ac85986a91f4200be7d7868b007100ae0158f6d00da00bc8758f2f00e601847d08faf00263e5c3d1881d206e1e347dc402f805e3df40398faf00c23e84344802b1eda004c7cb82f11ebe3e2c02387a322b604ea023c2f11ebe3d140328faf0d12004c7cb8671007a19ac7108e250f46207440d903720aa1f5c3d281211d26088426685110a0e15e477c83150c323e1487484b2805f3ebc0158f6d00c23e840178f5f05e61a2403690eb1e5e011c7c540739f5e01cc7af82df1f1501ce0308fa100563db47d7802f00c702847be402fa18e010c1a8802e80c300ac01c4051878e48c2015cfaf005600fe1698f8a805f05bc028402b80563d7c0098f971f5e00bc7d982fb1efa00fc89a8f16807f00bc7d98faf00263e5c335802b1ebe0bec7be803f1f4201147d4868b02ca15bc28885311df200dc8bd40459f5e1a2c0098f970cd61fec40d87e9116a3be201fc02b1ebe00bc7d982fb1efa011401f8f16808b004c7cb8faf0cd61f940308fa9101e04e201fc02b1ebe00bc7d982fb1efa3ebc0098f970cd6471c7db880f00c60a12017c02b1ebe010c7d7868b00263e5c33586a7103a206c81b86e721b63be40178fa1007e0bd47be8f8b0eee430c78b8a831e8900fe7d780131f2e3b440ed816902ba3ea47be87e51e2d00be0098f971f5e1a2c33586a7103a40dc86d8ef910361b9c0158f5f0f3e3d5445a8f171efa045417a816913fd00ae7d782c9005e2074015402f808a3e8403780051efa004c7cb803d1f5e0b24711903720aa18d43f08511062a01cc40d86e701163ecc32084d7005e3ea485e8ef9007e05a40838109019248d411f85b0805f0a7c18d83ef1e2e0184017408b9f5e0b240098f970cd600f482a827f0fc240dc0908635000a3df4345826300fa126c89086bb0a361bdc7d4857b077a089c0b7875502b62912039c02b1f5d015e32d86ce808b004c7cb8faf059243840028f7d008a05bc02b4045a116168c7d782c900263e5c7c5868b20f63ebc86990c307e23d1410d832a806b158c526402f9eda3edc8db918a805b448c7db40139f5e00bc00985011d79004e7d780131eda00d47d0802d1f5201147af809300e643a2022c0131eda00d47d085431e2e01cc04a889f1ef900b627e802e805743b47dc401385aa00bc26d802d1f1600ac16e8f7d1ebe09a405380451df20cf43a18fb90cd2022c7a28013016a14bc0b691ad0f06042205acf171f52150c2798fa0814f1a2c01784db014d011602d84db21de0302015c02f09b63e2c17480451df200ac7b6868b014e115a015c02b005e136c01a8fa100ba20047af809300e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c22c87cb19d23fac8078d128427021c2138212896b1b2c362805a896712846b4449f85060f0424f886c8943294465c81631ad5127e1f28abf1b1a0c2c0d280268817127c63f43ef87de34da01bc48b061211ac205803704fa019c0398def04b500de0f081a1006d127e1d08d36893b32e41cd8d368937118411c4457915a36f221cc4ad0a3d102e2358e7687fb0d6c1bd43f996922cf420c8b0c87df0e8c61743ed88f211cc68a43d3874635ac5e98c2f1146393468943c988f211dc5ea43b58c422f4a03acdbb1ad5001603a8004874b01d4393400980ea00221c0c0750e5d0dee03a864686eb01d43e9435b80ea1caa1acc41f1a250d4665c8d6b0736224219dc3a101890cae72a87e71b750c8e097806482c7158c0b1431f9b6222820a1c41f1261050643a81430282053c750431b8db6156c8f64187830e0c6a077d235034240a4935827d01de01ca18ec47908b636ec1c98ff0863701dc0ff43178ab60bee36d900485e711dc1c98f9d1e090bbe242870f044a3fe442783fd0f690b9e1e0856085bf17e490941e99ff2213c0f442dd889636a203ac9b51356185403a85fb0942127c387822322890b6e1e486f485ab0a1c12d42d38d961c520c2c47503090b3e0c6895a859310946d042698c4a018c12e422781de03fc013421b813640a20fad14301f2182c72e81a10435011e023925d0356068414341e983ea1c6a01fc10f060a00fa023c1e924b6497402384490882049c24c8e8901350626312828704ae0b24329407580ea268416789b51356230c23782d312ee089c0c4833b0ac621fa0c4c2690b16173c40987cb031211e4450889c84d3173c0c688090fda266424d84a10bee164a113c479031a185424d849f05aa089c44b82690b9e261c40982cd0f9622844a542d5831a18542ad8269130e157c2dd897c85a748d446142cf80ea170c4d042698936128413442cd8afe181c2dd8e37037223c440b85a085971b3480f42c981ce018a162c47302150b0e2c381ef034a449215dc18d228d0a6e309855280eb01d446142278bf2089c814429983c607ac04d421b848e110414382550ca6079410d8072850f049c0918026850b36bc403427d8916019c12a42698bee164c3f6907480eb01d44d5426391f200ac15383b680eb01d4308849b094226642fb862d10d6202203ad22300ea2272130c1510912181c12a825b03da17a404d814b047d0546093925680eb230c4d5826102a2074c0eb82851332074c47081c900ea18440e981d704c609a42fc848912be48dc13e42638f060724468826312890a160e4896b11a62574131c48900eb0954237923500ca01d4131427f88f209ec450427d88de070443f898f0d9a26d449184790742381413dc7c904db1efc135c5630b9d09a622c84250942127c085843908764512131c49b093a167c7c6426192ee05444cc89ab0c22127425085ad11861fe43e589b508f222843c18956847f01843ce421b8bd2052a0a8c23f117e086c0a8421d88de1834359895b009e131c33d881e843711bc306858b0d6640a20a8c1510b46162c24d849d1f1a3ac427d85cc82a308fc45f89b502a217f44c5923710f2126c04e89531efe10944b841518b16168c10e861b0e1e126c250821b02a21fac130423f936a08fc2c585a3043909861038592847f17dc30d870f0b16168c321849b094218fc31c849d043605443f585930b22066410482070df620dc40e823f0b9a136c35184f30a023b7211fc5cd0c7e18e426d86a3093612747f084fb1db1087624d849d1c1608747034227819e147c110c7bb2219087627985cc8437128424f870f0c361eda10bc51f0fbe164a0fdd22f03eb15142f64151894212740a841db88ba109488087ce833f0f0449e415182a21fcc2d6418f8d72207a0c4c9990372255a0c2c39b1b9506060438427042905be033825c82d32fcc71b416588f21c3c182845b058900667fc884f0031058e09885d307690586088815da06a0ca20a8c49f09421e9a0a6c4872475052e04d9139019905260d0809a828f19a462b41458752132209dc52d097d04e611481850be504c624185630ca904861cd8dea822317e488c40c988de2842062c45b112103060b4830f019902de2358246816b02d405b8a65033a2b4205bc19503322d8205acb39155e065c66a401385e21d32008c011002502be0088700814f004449f40a18022192204dc0110e31025600887ee812700441654091802223d2047c01111dd022e00888e480e70044471406f8022236a036c0110eb101a6008884880cf004446c406580221b72031c01103e9018600888c480bb004445e405b80221992013c011004d016619c82988023004409840478482090c22085e104b1011622c8890807f120c80040398ad605ea016c4670675004632f86590ca2198c4d48975071e0044016893b08ea00fa016c01112ea02bc1c7865f0cb209ac13683ad11fe00e401686df071900fe460803d8bf6117401dc6130eb900b6460845d08e212543e487bf005900463098975015e0e3c118840b0c1a11c400888df007624ec1d683ab090e23fc49089b3064e116c451841d1136386c500900b2446151491b89850b7100ee057840b0022237c238860d12ea0e3c7828ff90f8238143c289208023122c00889b30db624ea01cc0af04d609a40b182e080633c247fd8fea805f) (ReplayFast.packedGroup 6 0x116c4cd41398c1a40a49358551031204e4192881e8aa319442a18651016a28fc0a084010c2629242fc85511bd6116c50b46518ac619421cacca3072a3192328c0b50cb219543298651072a328a32cc0b5057e195605a83b31205194e8208ca48ca3058c61c464d8ab628ea31fc68100b50afe15f83a11881114e047895a853b0a74026804912b5000e001863f08a5191e23f86468c931b6c50d46478906286a321c61323f118fe35c8a0e80a307c4028463b82c632ca105c20b1d49174e2e98ba485a33e0c75a82d11ecd18e611687308c6b0c9c7848bce8c0f0d3433e834683f30acc0fc84108ba7058c5ec45b78ace32b22cbc5fb2321115e23b84568aeb066431584cd87ba1eac4094457873624bc4a442d7823e133a0cfc11f1b3102de3a9880d110502d680e80b7147e02dc0c185bd0b8202d41e685a30aea0b5c7d38f8f0cea00047c18fa30dd21a1c0cf86fa82b312d4755413187d2390408640b7a03a02dc09880b5079a168c2de85c10aea425416b85cf1f4e3e3c0008f831f46202437486870ec605640cfc835107a20dc3eb86e120ae2074266870d1f320fdc2db8f3e82b3211431989e0828311cc23a8a1a826316f40ac81310bf605040cf901d17950a0623c84731771067e2fd845682b304c42b185fb110620343a988130f9620243b186331952033c140848b0612189422e85fb016a11940cf85c303de096c146810f068e0e3c24a849711220564239820d15850a0609885fb110620243b18dbd10261f2c22e80b5033e418c24a839b203a32b2098d01d016e3b1c2cb80b71d8e220c403884f0c26158c05a83cd016e0c542b881311c1e384c0f78029051a3d5c7d3867705021dfc41d86fb0dd21bac86887b70a0e2db2098cb3502622e022dfc56716d516e63048eaa8aa7184c283855b0aa516c608f8ea08b370e6c8d240b58b8202d22cbc8f715f5161e239823c816b16f405b80b48aff17ec2fb8b548af717ec2b7c5f716e515866998cd110ce2d72276c615212d138668e8b5110ce332205ac5c3203a02d21fac9d910ce289a1b8c37107ea137c27043f59f3613b475943719f1a3e442738eb085a711b416940b58176168c84a85751e5202d40008fa31f4e3e0c34386690dd20f6437d8835107e1b841b8870d1eca0fdc1fa8f571e7e3d9c82c90c70b6e1302051c0a313be271c0ca8a28827f3c0c752813f1dcd150e2ad8a4889f7047c21944cf8c2e3a6a266c4df0f4643cc2668e8b05823ca402a90eb1d6912661cd8aaa843b07442cb41838ace34a205bc18314aa060c3b48543016e0b342df821d0bf2292210ec615149208743e487bf19a618ba1a2c417021502de05b854303061da4523859d10261f2c2e1821d88f227244508a2a816f1da410e860d08d60f347558585096a126405b8c69034a03b41a284cf09f5154618b8a228a87060c51f453b88f2201c409891b114914de309810a8a5f11e4450451f822a3292260cedf09823b5c7f2451788f2120c83245158a1e2b0c20b8ab482df122c0b7450f883e109466344ff86120ea4235897e89fb0e8c2a444f7882e0c9a090c45902410b2e22c88a681db03b416544e38bee138a259c3c71ca1060e25987690b8613dc0c188f709f317e46af41838c2e1da41148acf1a56159c2fc862f100e3fe44a48f09194a33f41848487201e16f411492350306394a27bc5bd09ee13e425944fb8b8242542ba86e31f463e3c7ab87fd1f3113e63b484f111ed13de25987690eda13d62fc8d2889e317dc2fc8d50850b185c142862e896713c42e184b317b21da423c84f50f062f2c53e85f92232204c3e588a1175d13d63b484eb0c1a40a45e580cf14fa446427a8809175e1eec4118eaa89eb13ac279c4790c2a13be22c84ee89e3170c5e084b3a4d616f431281ef0c1a48d481480ed00c6096412b813509663aac1a2902a89df109408541ef8c4a122c12d825903de019a275c5f70bf22f1a271c5f91aa513662ad8a4a8637120c18d422184421f6226bc6170e722522261c2831ae240521e5c45500af0f2c40f864d00ad12ce00b800b0385060e0c18e50854b0a9440f44a185661052205c18707050fbe2fd88f6879340d408843b588b61d721a8c5f70bf23532119c2331ad10b2e07e8026846729441198d3716f212cc2b1846d0bf611746b5861511220d44317838f10121d8c6de8ca91aae033c165427996f6219c6b0423394a235ac69b84790792102c63f8e050f921efc0888d5709421f047fc823301de0ed213bc27704f20ff21e4c4a10466294401b901d1a6e35ac1e484d51aae044440987cb17a634dc67484c308b20fbc2498e4d082e344a26ac60d035a3aac7e4895a83bf077c262c4d5001108ce1198d68896731fc6b58b79093b11e42fd8980846729442b18a51046634dc2058c7f10a235aa1e9ce2d011509160cc8210846735a45288233093a0c241f7838f08da34dc5718d6b08f209145bc845d0bf608f41e98ce910da405468980cf083e416a122cd6b08f20c24528901d0ac6355c2fc8111200a204c36887cb114233a46fb8283202a0de48158360846712cc528824515c234d404e8ce716ee116411980d9203a3552122c4b314a2158c69b8b79048a35aa25fca6b048a2b92259cd690966407425f8a5089872f4c6ab88ed19d112fe69b856304522b8c6b58d570c2a11e408885f91bd6)) (q (ReplayFast.packedGroup 6 0x5540e5845b06761dac20f8a348397055412685f90c2a18bc40987cb0a5e20243b190050da202bc05a80130272073c6de8b25064e3fac27e838f17ce2fb462681cb1f8a04b4229429788b61164505424d815e0f8c69f80af049a0a5c1d2ca3f01b604441bfc8090f76063c3ec435383ee48f214bc0b518c9093605780b50212093414b80db18f10a5e12680af016a04242538b1a849b02bc51f41cf816a28520e5c48b0712499c2278e0d04d105569328012815f004c312910b027102163b186968027004c0428a7c8027185c04285f9002602d4345862f10261f2c0578acf139605fc55240af8c2e18bc05a81550271004e0428aeb010a02bc09c801302ab201c7fc85ed021e204c3e5848515462b34702845b073a0e3c29d8a911cf62b0205fc1551545004e04280af100e204c3e5813906120eac21881cb01ee02fc00985c10ad9072e5368acd1582246c8e541558e7e29b2057c6170bf2350431740139ff2213c7238dcf06fe05d42e08012810b02bc04281550ace27d20aac08517b202bc05a85f90c2a18bc40987cb13ea2f0428e8b9a810b02bc1f180af02aa04e405a8a550bf2185c042862e82ab185c2fc862f100e3fe456585f90c2e18bc05780b5027228544038ff91c72072424288130f961bac51f923d215e3812042c3530ace185c406875310121eec40387e31ff217e44d88c850a0e188408985550aa6036c21b824d02aa1a3c2908745039e072c0428297105a0e92204c2a7247a10340e491290811147623c8020849f121c84440af8d1a1a4437f824f015e04e42ad88130f9620243dd88071ff2054c20f88410a3a116c5cd451d8b7a08c423580f70756407c35c86130bf218d4370851c8e03107c0a940bf861202fa37fc6ff0d19190e08786428dff1a4440987cb049e02bc09c860d23f62f642978baf0d4b0f04351c2e71c851a465e0824f8c2e0b7c1278617015e201c7fc86a2849f185c16f824f08ee185c0578139100e204c7fc87cb0c62094445081c9021e12c491e9171189a181e70285d7873a2ffa258c487045211ac18480f70bad093e30b82df015e47ec2d182fb0b7a093c69f40ad875a0a9c05682fe849f2024403884f1ff20fc430b85f91c7217b491786ab039e072c4b98d31049e3192148c607119102be09c80af05221a4434642918c2e0a4416f8617100e20244098ff90ec61f2c31881c909621bfc8b886ea8523185c16f8b5b10121d8c39f8c64815f1a34380870d015e0a0457d88130f9620243b1845d177e124c20f85bd176502be09c83ab0612121c23686b7021e04a435280af0da239448359027078e0ad4148470d97821c0609c861705be185c403880910263fe43b187cb1e121c0423b863104a212c408786b7064d1c0630b88071ff23c242fc8cfb10121d8c40383ab08622d7435b87cf02523344057900e8dff11dc4508b3e8def116c57746f58c2e1bfa379c94d19c51bae40388091ff21d8c784830c8c871b4432146e78f9e331a370c5c1095a2f1236ec10f06351b362b38a228d8b158c26b46c18db63e9235ec4830e1e3a0a35dc6db224d1ace05a8c848d5f184c354d03505bd1a9e36d8bd88d4b201c3f186428d473c240a9469d991641b459a430d864e1cfc62c429180ba12d41a6834b061a22e4148805a8d2f2d3c39f8c5a89b3159c26c469190121d8c5cd873f15f51a3630982de8d17159c4e4464d8412262224fc5630c990e56235849e82d311a40b440598cfa016215fc395027a0afa321c55b0c85150e2b18d9687c7158c2a143e187c60f82140c47705011a2605a8232828b0c240a240a1890e028225bc675096d14fe30f853e8d0f11dc4844685891632aa340c46511d519fe30e9184876b17dc1da467b88ea11dc5d0467988ea11dc5d2467388ea11e4512467188e625e2336cce3047a2dca09cc1390b821372335c5631389199623c85518db617ec82244c58bf611740854375883e154217dc55b1a51093e346870f0f76089428381190da61e9c377870d07fa210c28e86bd06e904e633282fb0272131412785f919590b3621284591c35093e55584770c2e18bc40987cb1142322c23b86170c5e201c7fc824f03963a8402f88090c1a0b3475586b9197e40142768cad0d1a1c3c3dd82250a0e046428e86d3127232cc3d386ef07f91316332813908ee185c17d85a30cce18bc403880910263fe43b187cb049e19ac26284b1166919ae55684b1166d199e2fd85f91659131623b8617154e222452e85f909da18bc75088071012204c7fc87630f96093c3198ca9239605f402f879900660354262413985f604e45d2466599460bee09c82fb09f204cc2d8c5f9179512c622e863304124a2217dc665027216c417d44af96262c9c4238b4e85f70bec5ec43fd896212bc1fe43178bf20c5a332c1391a52184c2fc862f100e3fe47828bc085af120416b46638bf217dc56a4661875e130a32fc73f0f9e311232cc45b105d19561c98aa2864b0e5c430413982720c92328c4750ca90c961928651195a19645b686db200a196e2de8ec68cb317ec309862f100e213c6dd8d5e8cab0e4c7024651864a17e4309921310121d8c3288aab166a2efc329c5bd196519462fc8613242620243b1831715d62e045df85bd1acd154622e8840864b34a465185f9064a499469f88bb19f50c9636d8d3e8273499431281388313) (ReplayFast.packedGroup 6 0x2c5200dc42900350d5607e8343027a044440487631b7a004c11985f90ace13b4385832701fa0d0c09e811110121d8c6de88130f96004c11985f90ace19fc0cb83c106aa211c2c28aed0a322c021aac11110261f2c19284a2868703f42fc835506861c2c1ca819706b2054c0cb80fd072a0d541ac84670bf2167440987cb02720f0432f86510c1a1a8c5d2866d874a3aaa32fc197078203f41ca835506b20c5c30686a318810d662fc859d10121d8c1a1870b06b20c32326c44f088a0fa21acc5f90b3a204c3e588090ec611e41ac86511c0a1cfc59a839d05ce2c421acc5f90b3a20243b1860716490d561ca80fd002619341aa8c7f08b60d643b5464d832e03f4009864d06aa065c07e80130782197c65c860d0d45193632687c30ec62de439f8c7e8c9b193432fc65118fd193623c85f90b3a20243b186b305ce19345909183161919368e5873f08522f92303c633087b06348ac4395832e03f400983950bf210f41a1870b146a17e41a1870b08f2411436881390c0e18d65db896d192d181e2fc83430e16167440488130f961d8c1928c09064e15561d7868e887b29448fd8615087a344c1ba8b78872b065c07e85f90026155409c859d10261f2c3038229201e18848fd8395140a0c9451146218c42211c5c74621864a2e92303c5f90b3a204c3e58585094717e42ce88090ec6211c8ac84a3162116161928429092e12a41c786811669155652891fb0aaa1f0c3b1915909462de22aac5550b0a10a48e58b788b0b211c5f883ab0d022fc22aac325108e30ba1aac5f90f921efc2ce419781fa17e40cb856702220cec40987cb0a5e313407e81970222204c3e5852f0bf2159c009813d046613b43858cc50222204c3e5852f0bf2159c80286d106aa392c2aa842917fd155600d8bfe86ab044440987cb0a5e0c5c645419781fa004c2aa8585145617e41a1870b032e0d5422d8c4c86ab17e42ce88130f9611e482286d10c2a1d741c78c4d0ca2181c662814d1915065e8fd819708ba2cfa0cbcb3f0c2a17e423c875d071e042c2148343208a1b442ce8813101204e40cb8baf17fe220433682230e160d5464387630da2392c34e435588da07043878355198a1ef424483b9081a160415784b48b0b33a42aac6150a5e10f63e487bf05bd0b3e22c839d04e60cb421e83dc81fb34fc009864d046617e407e82cf08d228fc0888807109e17c431a881f0b0a33ec1d2c86d0d6a400c6b842cf81fa19342fc8a3f022220243b1865f16b60e9463240fd8bf2004c32682330c6a28fc0888807109e17c407e8cfb08d60f046c68585091241a48c6807703da056e45c886c81fb004c3268233147e0444403884f0be233ec326801324c618d451f8111101601fc40687530ace18842aa8ca30dc2333c60a848904520c2472883c7010e060416783090912033c07e80ed02b6019c159838f07051b8627f8011028916be84f8db90385144e1c68641209108d638585ae832f1fb43b185f90af2065c11a92690a26164a359cc3f0e7e2cc2326cd3f0c9a004c30a86b302a634dc2f8870b07f6075c42a8ccf0e661e0c8088d308d671934009862102a218542aa8ca30ee607b410d4697875a39ea348c70b0a511a3e14184c323460802338ce4101164632326cd3f0c6b193431a86110bf218b4403884f0be233ec30885f90c5a20243b1822b16b61f3c39f8555199e31948078ca28cb748542f8464d802634da31acd3f002618862fc85859a6e04e45e041f18912096c12a85e103e115562fc84a78ab621c224fc55b0e16151a190c5f11b762ca20f8c15104c207b404d881102e2010412141cfa4d6427c91a41438d521cfa09cc4851305035e24089828027035c0098ad881af050c253801301ae06d42de81cf08b604e46af41cf816a31ca09cc615016a13c409c875c836b11e42398d088273042c20f832081af050c05a80d7027206d481490090b7a394a0a1c49f0272035c44584a7002607c40e78c7508b6050a0e7c1390026035c253849f03e2222c30a855508b62e5c2de81cf129a31b22aac01301ae129c09c888b093e07c40a988a3179507c644581f1036a16f46af8615049a337421284f1021507e62fb810a828707c45e68d090c2e050a0f8c47908ee2f320dac4870452119c05083c10b0a45c40fc907f00b607c41f481b5004e0f9c18783e0893f47ec06b432194620e84629424d88b6116462441cb88ee050a06bc0d70aaa004c0e589dd016a2c741d0824d13462bd49328b4508e6184c2b1865b1bd5072e0098555016a0c840e58a4a8643155400980d70aa6127c9328320893f02d44f99251172d035e2aa80b50212004c5a98a3b18ba035c24f8c788aab004c5b581390aaa129c009812b1846341c338841f120e16f46a843218c2a16f4190894d1aa11556253801316d62f2c2a9c45d0bf6185c23b862d0216193419944a7802634a2229c7cf19950c8640488130ec61f2c5df91cb083e3402126c45b08ba2c72122c45b0285073e4038ff91e12341a0e5d25118e9055e54d89c5249e299a0aac3ab126e0174236902512c902de19083dc815f106c1224013802602dc057813902aa07bc4e4925124d629b20aac0b5154502de2ad824d015e004c2fc8155016e1acc22d8a55074221dc68d40b78bf2308c08786b314aa0e8406d80b702ad055612680af0bf2185431788130f96))) (q (q (ReplayFast.packedGroup 6 0x1d8c00c8da28807100c26846218136091a0b2c393082e0eec0b246079b6a48622c2c7630a1d15de2058e508a9f0eac80f44c9875a1322290c41714c1143e3008ca889ff18044b04403929e100a259c309090e12ca06cc0d914b1100e34c90c1070d0d861b080db01b2296a1b0c9b901be26f209ccaeb158236ac571405980b2357c09c80590026355c68382358c2a11fc38582350ba214a209cc3610c1a11bc201813909fe0d5433644ff80b20d84201813909fe11e430a8cdd0a5e116421287c902161efc27885cf00ca0f8a27fc0591a51128e03281cf0ee504e602c8d2909461ab45e584f10271128e02c8bcb0a8233721b0c40300b2128c115848906c212c623483c110da0ce4098918c86c301641b085fb16d50d86756880910261d8c3e583610a5e337219cce370d6a0f9c19c9002895f181472144a397962dac2fd813888d721643df845387c618a2201c0590026355a11ac5f103ae08d2200cdbb19350fc6187802686c3114c5a9421d883e08721acc42522d909862658cf08117132c2bb85ac80cb0544130812300ca08fc030844301e2026c0459200864b1b440a6430d97360e745c742df857e1002024c04906c10b5e2e28b6282b711d445040fd8ab60b5a072c3ab0d0102de30b80e505bd01ae08f8e8c80b303f402c806b0ace173c40488130ec61f2c05b815b06b2107c18641978a1e07c424b88410742316a0adc0b700d604f40cb815b064a119c114860d0e260e96187824e864b03f402c832501fa016403585670b9e204c3e580b706b3125c120c3a11909056e05b80fd002601ac09e82330ace173c40987cb0bf219fc0cb805902b60904173c60d08ce19b2162cbf70ca22fa2120c241191a310c21283a1092d02de07e806b002604f411985670b9e204c3e5801b0bf219fc0cb8059058a02dc1738bd90e0211ac1848229091626fc24b8c35071e13fc1418ff51b1e1b2c03388c885cf159c2e788130f9633bc1658152816f159c2e788130f961c0405b42c581fa01ac009813d0466159c2e788130f96006c40387e30bf219fc0cb8059058a0b9c3708c3485cf2e440a286431c950b1607e806b002604f411985670b9e204c3e585f90cfe01641628355108e0b9a162c0fd00b20b14192c42519dd0b1607e805900d6159c2e788130f9602de24b839b197d023e33c88a080d7065c02c80fd0bf2004c04780b7058a35ac308862d100e202c4098ff900fe1f2c788832506b201ac50b8659146d01ae245812b04aa096c0e4892b0bc2024c414806b00ee06341088429083e302c1d682fe86b32e7432c8bb8864b184431688130f96418c1ac841f06490d6662d865119310c96308862d101601fc085845b18b6075c6fe42c58bf2143c0f88325046628dc30882c4864b0c940f8850f0bf20d64308810b0c5a0a04405807f0ee607246fe435987da345424987c10f923fe43df854f17aa442c30782de864b07c428785f920c635ac308810a83e3116c22c8c4e816f47ec52a408f832e016407e8013011e02dc0f883c10452121c233907f0c1a3aac71d8e42852304ac88581510ee617842f481ed0296024a0f8c08f0bf235ac308862d100e204c7fc87cb1e22056c0f88a170ca228920f8c1510c1a40a40738092816f004c07e8059032e023c2fc8d6b0c2218b4403880910263fe43d487bb0f963c4452a80b717b204ac0f8838f075a125c2148c34816f09042fc8c43191a116c21288a1205248d4283855b092e10d4067818d016e1482120c4750ca22284627415b973a19445d3408f8bf235ac308862d100e204c7fc87cb1e220a4452a8229011e056c80782e682b703dc2358de1048205440d2815a85cf2e9c1928b90852335ac2fc86110c5a201c7fc8f1105220b9c52a430b89fe019c0a242e7896204ac5ec42919ad617e4308862d10261f2c8fd8a2d0ce62282047c0f7075e0a0c80a83e50616023c04c82ad2415065e02c80fd032e159c2e788090ec636f45c0419780b22e0402c80fd0026065c6b585f90c2218b4404876300b21cfc64241978bf20b9c0cb8d6b0c2218b440388131ff21eb43e58f1106b20a444f18afd166e2d3c184848b02560eac20f847303ae0e0c420829f08050a4631688090ec6119422e82390fba033c1d2847108e6418c1408a371a220c2409583ab045638dc4df8290874b117431688130f9620243b184930eba10a420f838f0d1e302a1acc61106b211745c043598c5a204c3e584750926107c68d41978a1e065c308862d10121d8c1ac84730dce2d3a1acc62d10261f2c450810b08ba2d020cbc3ed032d0b9e2fc82e707820d64308862d100e20247fc87631e220e943038afd0a322cda1d2c62d10261f2c1f88315064a12bc316839590121d8c303435996f6154c5ea8355878212241158e510616119433842e785ce17e4308862d10121d8c6778343a0da2e02173c5f919d62dec35787ce832f33ac11e8b7a80b303f42fc8013068604f42b3823309da1c2c1aa8153002603f40cb834306aa0164233813d046617e42b3833b0cfe0f0418b860d1d56390c1d282e7172501662fc8567027a08cc276870b02a6119c114811110261f2c09e82330bf2159c33f83c10c1a403c4238eab1b1a18841f3848900b10d5607e83430222204c3e5801b10121d8c6de8013027a08cc2fc856709da1c2c19d819706aa2c6457f82e7062e) (ReplayFast.packedGroup 6 0x7c0c591fb01320814093835508da0b7475585e10bea0a340af833d04ae049c75585e1031644f422483c305a9095e8d68205074e0a3c07b847b05620a840c681bf002e0adc7e58fc71dfa146c69382ad16d1057e0af810d0401057e12c844b069e057c12b428d824e0b7400f846d01e60a346b8834e85bb007c093833f0402007c19f8335014a062c8fd82050132049c1aa83a7051e11ec158846d2056081431c81bf0016010415b82e085630ac460942a586962e1407982a485632c3c4838c26854b043412c428f99422ccc65889f1120d03de67c89f101ed062e0c582a517ae029469d8d171ada2f2445140f79696241c6864099824e0294102801f075e44bc3e684c3078603dc07981bf1c6e0ebc26187cd00ba0f1404c84b50562482a0c5c127003e039400f8127108e0b3c23683c107ce0a3c72080a5054a062c48e8d3a8317062c7b742cf859e34ea0c5c46d067e0cf40e08f871de2131c7bf851b03162da2167ccbb072e30c2156c90712c235920c5cd270cf6062a11ec5a90421049e69d8d6d014a11e41528d5b19da049c5be418b920e353a093c6010479029600f901d0149024603985e30bc2096412b8449024e0a1c048818a854b47ec00f402b9ff20b7401585ed055a043c04a911b004d048e1e0925f02a2048c14fc1a307d1076e2348dc08363117c18281b0803f007c69d40dd997a34641508c32805f197c02d401f805e356c641829f003e03745eb848b0256345c6b6845b03b6496c3b98d6903ca078404a838b18620e74103c41d0531076e91b8b7d1a2e35b423c8ae7083e0dd448387c11ac6213c2f88e6881bb320c00f8d1703b62b9c06e8d6c83b735b422d88a2803f35b423c829f005e356c3048c83003e217c91b8ae716fa077c618839d1c0a1f0c3b187950f52269437e8c310852187c641845b19da398c0ca83dd059e0f7c1de866f0df220e470d88270da61afa00fc29f005e356c30486a517ae00bc6ad801f053e35b46418ced03b6108c61883ad015249c20edd23716fa11e422d85c91ac6219c3b087631ff21f0c2f68e39091e043c0e4839d020230c200fcbd7053e00bc6ad86091906081c3528b7d17ae2b9c6b6845b19da10940ed838f073a30c4153801e83b7109423c845b091e076c3e085ff1ff2358c4ca8e68840f081c573429f990632ec18e8d6c83bf04ac34b41c3815615ac0b941938d720cb20a2cda50659018e0c981de807f1b242dc402f8a220294641845b007e2df439f87630f8600bc4178d16805f320c01f8b7d0a2202940318d6d08f208ac1028489005e12c4676402f8a22029439f87630f861d9403f8601084a076c0178189071e30c465d812b16b207241ac406399062df439f87611ff22f5c23b8d6d028a24cc71c8d17039245c491e8ced005e30c201fc1c31a2e0a7c5eb8d6d0a22029401f8d690e160fec0eb861b0be233b442a87830e6640446b1403fa052039c9358c83111618940318cbb04ae187c36d82a5007d070e14f8bd7205249ac91a846f0a22029410282e70912019425181c305d718e4063881e853f320c22d8511014a35b414f88a31a2d0a7e28880a5040f11bc3068c83040e3aac1e086a50d720f9c65d8271054a099e18286510f2e0cb2103cd6d0c4611dc641845b19da10944508e1b0d0e1f043e187c70da207247fc87950f521e442f6810f04ce2dc420a8c311cc60a7c1ce82eb040e063c167426788b610941338cba85db178412e429d88de1834912829c84cf092c13342a58726320a133cd7904cd090e22783c51191086e283855883631b6c17b41ab89122ba2052c0a51ab504061d68b5881ab06ac12140a59a7635b409e8ae7014a04048fd89a718622df411180d5197606c420e84231a2e33b41aa800917ad035608091fb16fa04a406a8bd6836347ec5be845d186232ec1cb844c820311e40d8810104362df214cc4791cd9086e618808d190504066188c83073a116c91a9243031a33b473181010846345c1dd83dd0f5222aa0d8c14519060ec4618839d2052490c85d8ced1cc6108c7df4101a46a0684740821a814b35b45738299036202940948bd6814b029408041b183622f5c88a877310be04ac6b481e103ca345c1c585f10436033c429858516f906c61d684790c4606c46418b7d0e7e1d847fc8e3904a207240878b590b8639e468b41b1a05248d492182a50362052214ccae71ada02a414c91fb075e32ec5be8dbb10a61d8c33f850e853332ec18e8c8284eb0a640bec2ad0821035622e8c3108f2023464180d50203345c06ecdab1c9103561d586810202108c676408d873a3a12004c39708ba188c23c870f092a13443e087c30f8e143c6fa8ff9109e1e4406a80dd1c72094491786ab02fa017c00286d90daa0d7c1b1835b00121cec39482ef0de20dec1df827508460bb417586a101190b7622782dc828b320c3368b7c814b0eac1538e6f014a051233fc0cf0b9648420aac5cb0ad904a63b9848b025607840f28154814b04a409280a5004d0e2e05483ad02e106c604b838a8347068c0d880268ce3108c24b4267a512124c23a8ba284cb099413387b48cdb32ec5ed8d3a8c330a3401345fd938e0e8454e45598c3248fa21cc5fd0a0e156421c46558caa2b32255c22323c215e4255465f890e0a9c727465994b2108c52f464394c2107452c410188620402268c4790ec2)) (q (ReplayFast.packedGroup 6 0x1ed43ca83b903b50ade15b803b034a0cfc1a585bd034a0d3c2fb84fa869f04cc6b3434b867e40745cd831d17b10cfe5e084810b7a34c40cfc5f7033d0cd602c8ac8862717ec27d42478abe2f120fccbc107262e6a0f4c56313e906960158c8a807302ac01c407b8b961372015c02b0b9200ec01581a5174a328c03d85c3197101ee03d8b35196611dc38b83950666077464b41a5a48600aa069c7bf0c59024e30b81e880f717ec2fb8b2e80c7118c83080d3046e00cc031405588b607e2015cc8b155600ec0158ba51946154c59a402b80b200ec02a8467228e06948af860b1b163aac5d28cb30bee185c80e908f0c5a201c64b83c11be232fc242802a80ab182c23387690f06003412382df0766024c7558f7b123214d47b8867500aa3dbc7bb800109d21ba440186fb1ec220d403b807b0fae3cdc3498f7285ef077476242e18a961562150c5f10e16215439982e080770a8401d8ca285df1b7492e42a1854200ec66741b3836644ba16ad17d129902fe05f8ad8857329b492a8aa2854300ec15082b905aa34fa173c5f119f50b56173855f05a90b9e2e1809116b617ec931887085c317ec11185790a8e14fc2d542d58b96347a150c03b05420b5415c42dda1622c9216acacd00b200b45ad42b9807634fc0b18a3e854300ec2fd86bb1a7d031e2f88ab6807700ec0638c8a851f11d415040c78076031c14742b180b22aca063c2b10076031c91b8b3e856300ec3328cee807700ec06382b1056e0b3c048866722ca0ae45988b2d16522cdc169c6110cb50b3e02c8aaa856f170c00942b18076031c15882b70b860ae68b28cb90a9a201c4278cbf0be2325a158c0c700760ac415bc02d16690ac601d82b7072a0ac215bc2b120c6117440987cb09262aac20f8c96856317ec41241a98c26484c6ab4185872e2c420a2c73f153d03de1c98b2481cf07b42c1403b818e00ec07391fb203a0ab48b285c30b923b1c5c0847508ba35ac308854d021620240a2818481cf00ec07b916501ce47ec80e85c30b92081a073c4750bf6039c80e81a9071e0e5c2618317184906a630a818a81ef47ec07b901d02bf016453640f788ba17ec80e835500b2004c5608ae30be203dc4298a91028b1d8c2aa40e788ba06a201dc03b2486039c5c080e70b8617240a28c8517b619446a98d5902be1f220a2c46908ea008c64286b907260c14328890f0f8606343ca8144854b116c1c98de282470c9c2f88b7881cf11a409192430cca2c942e185c908ea116c1c983051b761b6c42a8857064e2de45b987330f361c2c073829880770a9401d82ad80b22baa01dc03b246e2e0201dc45d0bf632141c9803a854b19941528059002629b4173881f20521ae40678aa324822b8c1938ddf0f250a9691b831d16490a861c9818a840f2dac1938b79093e2dca0d4c0cf04721d8c4048364830b346c20e8c3481e306a41f440e78fb60fcc1b34091a01648ac07880e7012100ee23a803a828341cc0c5875d08b62742093c70b0be21fdc3ed40f7872e081a063c0c701ee1a2409381851432135480e835520e6287c0a08a1b144a1b3412b4185818e03dc0938a2b09aa0d5483984750d1228d43488a54824f03dc34480c7024e322c26a901d06aa16dc3339063192e095c65f4127830a049a147ccef062e33720c2c4750d12135480e8355030a2e045b585bf064e17e412b4185830a17ec3088d5f0ace0a369268dbc830b11740c2859b1c06341a07bc0f7144603dc0638a2b24862784234847505be2854182845d04462954702890f0e1e1f040c6882b0f69095e38584d281ef031c07b8c8b24862cd462085fb130211e465f40f7818e03dc093415f8f7e1c5a06dc0db1ddd03de07b924302bd078e59385f11631057e0b18b8081ef17ec22e80cb9b22166a063c0c715662724555849908ea032c56c80130d1617e411986111bd62bac22d84ed15461c2c1aa8ac081974074551831d15d5031e11580f70912031c5158a23078211a41aa805900460b7c50a86b908b619443cb8df8818f03dc02c815f0c1212241e08469203a3aac43683e71c860ecc36180c70626032c83482f11ce9062e2fd85d481ef03dc5118059203a285418e8a5482bf322c093c16319dd03de02c901d05be03dc64b8cbf1fd6185411a87c904661efc4a6865281ef09ec7f5865118b103762fb88828133220c51b405d83c636e200fc01f203a007c2368127031608ac04c830907562254095848b137e25941c18d8f01e6017434d8077096a05bc052c5e11d5502660528099003e049c0c58355059e47ec07b858b0b7a0a340af8d17040a0e9c1e6913d051e0ee406e82571b8e30b2147cfd51f8618dc81c82b9056e23f403b88351f9e1a0c7eb8fd31d963d1c3eb85a909ce3a2a146c01f024e03dc71b833f0402057e00f80a5040a049c0c5835501ee16f404c83a7059e47ec0c6815f1a763fac3e087c3109e1d8c6ba8b7f1bea357212bc0dd054236146508cb708ba0a620afccf91696341427f8d1881ef02941028099003e049c0c58355074e0b3c8fd846d051e03dc23d82b10542057c12b828d235a131c16986cb0bc20d2422582a4851b007c093809903160d5416780a5040a0e9c8fd828f08f60ac407b82a102be095c1468fc320720adc47e807710623f547e68f471e623f3c3c08fd6851b06fc00b8dfa84af002c6fd415f814a) (q (ReplayFast.packedGroup 6 0x113c1f4848b070e1b7c05080e1014a09720a0c00d079a00c4009806d0ae2055c08690fb002605020abc00d0ae2016453d89c882830c048d69172821b0aac17f40b18c2218bc40987cb100e213c063839d0a920314561406d801a004c2e6800d00b20cf41e68031016204b409785710c2601b46e88911122a424c28c8a9102ae0d847808e9d05c63bfa036c3cd006202c40978209001a0f3401880b10ae2004c245806d021a141409fd04f21f504368d68fba81630f34018848b021a04fc71a80b0827f002c104410d801a016400983cd0062122c0868571027e0e0c81d857100b20cf428291ad0dc62a4209fc309061e35c408391ad1b0614144dd903b1bd9043600680590ae2375c6c189c88207300c60f82351511035e1d681ec8173122c7088254816702540cf406d889e1114720400d84560f34018800d201e0f04149806d078211a41cc81310d2901de10480b0805b158c502400d879a00c424580b908d2182475586c9001a04ac3b9802d075a090c098400d879a00c405c846900ee003403ec2f505120f9c10081ef0786038413e400d817201dc1e6803108d2122c115800d04aa04b4097837306da3ff4486400d817201dc1e680310c123aac059807d001a40a41bc8dff0e2214c48b940b3817201dc1c783cd0062182475586c90d861ae480e8469091604c422783c50786016c155826705fa07bc033810d04e208cc495838d0c22040c36885cd0626136c404832d0ec602cc2b180d7074e11e40a040b3841604fc0598f0d041a3a7a105c26914a902ce09f8ec30a5a02cc1068df281673adc75d863d1d6101de1e680310c123aac80e8469091601dc14481ef0416095412c812f072a17a405990ad055e140429c420b9b0e03841e1913c80ef1b24234848b041e0bfc12a824300ee01b409840b9879a00c405c8773221600b40e9888b0fa2178408681d79d56413410040b9a03a0edc1e6803109161824755901d08d237c43648243025e0f0c03382091bae113c09683630d860f1402d904f0172096431281d6841339c460341d7846617346eb86091d561b0c364901d08d237c41e2805b0d06144426d84b9062608240268f591522082c0eb8c0884173cdc7a08f331dd23a9c79d902f10010826403884f069e195c12982090415094e7a18f411e7a3a9c0a38f20817308ac12987d10b8216cc05c85730a860a8c4ed8f75098219121dac94d0c5a17ec5b043b188e62b0a196c8071012204c42787950f96031c1d789c9065a10dc01043af952e17c455240c7818e2b3a1d3ca2f046a2902144c289180d0e56096812f12290d3e30882b9069e29521bec2bd06ce113c72041ed83da2d621bdc10906eb055c1b08ef286cf0fc415e43659bba16821b1cd8b12010b5e52c8a8b0e7e2a020f9c4630bf608da0f6c2a7099207cc0f6830f05ae009a1afc62f06ce20221a7c5f113810ce6234833902610cf6345866a86271c5c2a68b7285af0a2471f83e4858727f42f88a068577113c20542af8a06083e097812d091608ac180820f05fd09a68398083117610bc4eb87dd1465099e1558ffc841f0df4144890c83a704ac245822b07560c24232888101f626fc4b2419f861e446a06bca5517024944642407d89160b0c6c580671c5a09a203cc8f103720cf41004031807606940188079159a29f41898a6c80f31e0c53e8481033e2b72018c031203a0162018c0090c22069401d807d00f21204018865501ae29b2091cff9065e2b0206bc18b159900c624084690c2201640e9853300460ccc3b88ff90eea1ae42e885fb00fe1ccc40388590b5a173c01883c122b20f9c0c68271041e139416b84810a663fe440381d3066617dc2fd857f163e0d9413340318c22168c0918b5d169e03dc01840798b4611a430881f914fa016406b80230782456436186c91be207f42c085c500b60abc208859f214e0ffc03c8371178907f60fc81db178211d415b40d78c220e5423a818b15fa08d4578407d8012069415d807d0d5a035c56e865509021c5c40987cb159a381455140d780fa069415d800901ae17dc356834e80fb069415d8481001201f41af878303f90d7e2fb836283fb2aec6d58ade80fb069415d84810012184406b85330f0617dc7fc87750f82216403e838f03fa00c47028c5483fb0b9c699407d8c1a00240d282bb090214cc7fc88070b9e155c0e980d70ee201fc2fb8eab00b21b0c01d8783091a168c0fe822908d23cdc16f914701f206346b9820f00fa0b8c0ba88fb07c20c0412f8c108577183475586b908d200240d2803b03f21e0c15d83c107ce09c45e0826717350aee01d81a503f20d7c02c837b07660aec1ba435f8c220d7a1bac1f906ea0e540a9841f0ebe3faa1cacbb1046a2f0a1bdc1a5007607e4308835f0076168c0fe81a503f20dd47a585cd09b63d1c7a68f490dd219a437d8837103a38ac214842117610dd60eb815286cf1d8c05f436581ae153407b857e86c70ccc0ee815286bf29dc5388a7908ea0ed21adc05915ad05de0bc8177012e02521acc13317010d5630a855f10e10d2e2b384d6856f1d740c586f683b717ec2fb8af68013069401d82b7046634dc5e981db1aae17e419f8205044a267c09e924316f211745ed8c7f1ad613440048239185e033c330433f80b22b8a0edc22508ea11a480e802318fe35ac1c9830508b6194438787c10f86) (ReplayFast.packedGroup 6 0x36653e862f0246201a05fc02f017200343b48a7d159a27241f78a6c8173016480e802e816341146cc8c7106650296704821480ab11cc29b402f879a00c4006805500260164052802f067e054c05c8a7c805f207c1148469090e0f041f3907f0cfa00ba052c05500b20f34018800d00da184453e8ad9017e2b345518a6d0ec211dc7fc808d1d0a18c4128832f15220e3c0e4810f16b22b02017c0a1078211a40178c3680ab0f3401886090d4a015405880d90f062b34052815281b3003453e40b180aa18241e680310d4a003453e80b10271033656080b99b562baa058c3cd0062003430486a500aa29f430b8acd016216ec5518a6d15d62b4c22d85fb0abe18bc29d8ac081632b04052c61715462bac56e845b00f314ec4a640558c120f3401886a500f21e0c8a7818d00aa185c052821d02a502960a98d3108fa07444fd4055801a1e0c5e0828102a6107c5ec8b9b179e185402a407d96ea36ac5a3407980f218241e680310d4a01f45ad8cfb0bf6423a03ec6170aa611dc1938245164901e63098609079a00c4352800d17822bec5db8281083e131203bc01306b6051453540698bf6097c582404b861e049428680eb019900361e6803109160034034822b201e02c4009805900fa0ea41d5833d00f204bc1b9857100ee012c478837901d9012e02582d11de62a2c06c89ba80f30f34018800d00d202c403e807900d20f34018800d016201f41d586890c22016419e83a9002608ac807848b01ae095431785710fa239cc4958807020a40344278ec3030e0b44161407d891608ac2328309137e01f4095888112ca03cc074830909160e0c05287cd05522442052c22b201e122c18483830d360af47089049002e05bc7fa85e70bc20f842e28f0a80fb004c115900f014a01f2025d09303761f4402582590bce3f8a052c12f025a02943638914814b11941848ee31bd2029203ec0130456403c03e40b1a03a01a2052c4650612122c115807d025a04bc486407d8612122c12a80b905761f32034c069079a00c405883ad071e00343c1807d00b2035c03686111a8202941e084ae81af17ec2fc8a66816301f41e6803100d20034095848b1c6e1ac432086cf209219f46b8889480fb0f34018800d00d202c4301807d097a06ec2d085e7221502c600685c500d20f3401880b1075a16f4095848b01c2035c209877281af0f34018848b001a01a409585bd01c2171405883ad0c0611a471b83690d8637c40eb8b07089e0f142cf805b1eb2035c86086990719035e1b880d681c3180c25e81bb0fa238bc2d040d78206306a059d253046d01f609583c101ce0a4c059802680d3003471b83cd0062122c03483b707d601f402c833d0c8215c430980d7209223c40dc8d7d213208042278d2e80fb003423485bd04660da430283cd006238dc36186a500d20edc1c786b900fa03c40708131078a016c155810d05f904c61e6803108d200343028e370d4a16f4119838f0d720f9c086c271065a173a078c5c50a8503860068469079a00c403e8e370d860da41f58605091608ac070844f078a0f0c02d80670556096c17e85e707c216842e2905f2391038623485bd06d20fac245822b01e211541b5827d06de37fc7f9869f11ad01a60068e37079a00c407088f1037204343209009209204c41f5806906221a12098c2c702d104360dc8e3708d2122c1b48d8b072a090c1f440e18162016419e85710c26035a058c00d0c0a38dc23483cd00621b0c35285bd016203c41cc848b08d208ac22a830f07d644f413e802701c22fb408686de816311a41b486051c6e122c1e18243025e019c0ff84bd03760d92036c05900262b8a006c06d079a00c409883ab025602c40068013091608ac234824f08aa050412a881f030e144a0a0c3cd0062003402c806d026235041d586131d8e0d7a052c0590026029425f83348263003402c833d0ae204c434483cd006201b41d4822b201e0c5400680590c260e3c0a08de1103e2c1c1a08f5715ba256c2fb894d0af2063440388091026404c42787ed0f9619dc0638593092e0d743bf883b0df61ba48688a93083a2b0a0a0c0591d8e18bc4038813109e1f2c06384970c8611747678891076104c600680590026184c19e80b1046601b41c7846910da2b742fb894d100e204c42787cb018e0ebc06283b11c09035e02c837a81630f34018806d06da0c44184800d09161114227813120060f9a052c0590c5e201c404884f0ec60ebc05882d680db0f34018806d001a0294245822b061211944df812b11022594079900f00260e0c34d86df1b3a363c0c3827c814b0f34018806d0256029444a800d0026050406b848b07061a6c115846908aa061c12e86df0bc21ac47554141879a00c403680a5025611a443680b8814b0f34018831100da04ac006848b014a35c414586cf0263113c1158eab103e178419c825c814b01b41e680310256122c222844f1be2207c721813105d901b603683cd0062122c11580a5061211941418ff5137e0be415584b4814b01b40a0800d00b20cf430980a505120f34018848b13f215c40ab812d1f0a24541ba415780da0f34018848b0282029414483890706409432582f111920804234881f0c7206fa052c141001a016403683cd00620a24052839513922a8c9288a6c814b0f340188311001a01b40098d7105161b3c0a082f1088a))))) (q (q (q (ReplayFast.packedGroup 6 0x348a06fc5fb028615344038809109e1d8c2f88ca918aa037c680414398fa34446a98473024f105c39040f79986339467082d319b102562fd8613012a05cc0b88557071e18bc4038813109e1f2c091845d112203dc67241239a66040c67a40f78596011468840f3998617c4672408596762dd45a38b6f0776101c20b8b5480fb021403e803b10ce1d8c4048b8880fb021403e812301d72d5c5988b7b063a2c8203ec08500521c5c40388091026213c3b187cb01ee168c03e83210ac2194459b408581d61dcc0f081e503924454309885f025600fc2fb802901e6049c0c3808502861aa443341438052050c62540858e2e0554404847908e602120c3c5f7036a05546ac8cdb1a060674137415588ba17dc38b875d10120e3c3b18e9102e103ce30985f7005202540e1817302e20e2c2ab838f0c5e03cc4048ecf0ec611e42398867198d03ae3b981e103ca445442f812b007e17dc0aa8613005202540b981710716155c1c780eb0c5d061658d87d5165505be308855b10e218a464e880710be05a64278ed482b3105c14c414590e23242093c1271a7e18540ac814502af497c932810f1a4a0c6c64f41458052055c111814502d231841778c3882d3145c8f08761109e369c2e18d38828b33cc62e8145193505660148157222a349463091e10ab649320abc03b222a3332093cd3f024e00a40ab870f0c22056417d887082b3326c2558c38824f00a40ab870f0c221dcc42f81c9024e33cc2558c5082af184401d885f05423302086c84f021905561038b80828f00a451541458d7a233a0a0c56313a9048e9328122827f20cc91e8411081e212c15a84430a1636fc02d4139878e0a1a097c12f119d04c669681b119e904be62f86bd19e901d6173807481ef497c0878b5b170211e408688570f362cd407b86db05b9048e5ad803b20c62e04086885b0f96048c092c0f71669048e22c84f7092104366dd8b34820b061459a40f38c2603cc82580e7909e1fc407341038be234da079c02919a2305c67e8c670776067422f8273083213340e340eb96b6201c409884f0f9601f422d8b8108f212441fc85f1064d039e69b85f104c2251a03ec1e3164101ae403884f0be2054a014c07d0bee17ec03583cd005200ec015800d01d62bec0d6895b248a1724067827101ce2ef2075c5c9173101f61e6807d00d600a40048611007600ac31688130f9619445e0407d80d60f34014803b173501ae0069243001a01ac2fd85f700fa0ddc2bd407d879a00a4004800d0b9201f2074c2e716b901ae1e6802900d600aa073c6510f2e0a9206cce05073a2c42014c00d0b9200349218028819b11dc19981dd064d01e6113824880c7116c30b862d2172018c012880680c7116c30b862d0a760c9a014c02900c62e6c30b8063001a01e458f894d100e213c0758b27163217c42e18b2080f3185c0318029001a17ec31688071012204c7fc87630f9603ac03c845d0c6603340c6838f227a19342248e4718b60cbc2e18c8080f3003407586170bf618b4403806301b231647fc832f18c1018e014807903b600a400680eb01b23f743168807109e2f4c5ec85f1176d017e387847708c617ec30b82250c5a10cc8228333100e202429d805f0ec643c4170806280f3039c0748b73001a03ac22d8617170201e419340e981d2039a075c46900e24562049c6170bf614ec3178477012503a62fd845b0c2e11a431690b90866201c404838f021e1d8c828873f031a44f4100864d08920f141c483831c8e193c0118d5e81cf2d6c00685fb0c2e18b440388091ff21d8c828818d22b233ec19785c31a6d038630a8479056d03662e1800c819b0a0424a40c1874242e205fc57b0c5902865ef9251160902462b1828480e70774343407187820cdc02181a280db01c47134043845e0e92017cb8b0c623032014c02f005200343b981e503c204ac1c5809502aa1eba014c00d005e1dcc0f081e5025600fc234885f09160df41c7910b0bc217243098091040a172c10c90d70402075c000874f00520dc41da8d1f10261f2c24b804300da01cc7938f2b0cd230ea039d0b51f1a051c7c8406d9f5a3e7c7ca82e91031010e7588ea5216a3aea01fc77303ca078488585e910be04ac245809f015201cc0608366805f122c006802f22a248ac80585e11f8a096a017c00d08d200bc1e0833710da0c3c14f402f801a170c01f802f0b9215c42e59095079a003416082051f063e9c2e58fbd1f1e19d40008fa30dd21bec41f88370f66207421587a307ee3e648bb8f3e805f0f8c2b883b71eea00347c182330c221724763862f10121d8c403884f0b963ef42018fa31f1e3e6417284df058600bc5f0403f801a172401f85cb0a8500fe1e6800d007e37141608469004614442e18233040a172c18985732412000440388091f063e8c7c78fa70dd2213c3f887630cd21bec41f883d106e1ecc82b881d085a10ac25b87a30be20fdc319894716e900fe2348023007e00342e1848b07320edc22783c3048604b40978067027e068c100874f0086172c2b9854300020dc47c18f291f1e42d47d3402fa4c20e84582400d805e0f3401880a107561a0401783cd006202841d5830901c602e4006806d019a29f2050c02f079a00c405f900f014217bc2f282db02b102fe05c80bf067a003401786890c2203843c1866301b1038619e861101ae) (ReplayFast.packedGroup 6 0x2fba007c5cf100e3fe40074023805a173c4038809109e1d8c011802701d60c845c0402790ce03da011c5cf100e3fe4309800f834a3c140fe400b8c1200b42e186270ad600a4025800b01ea05ac293804d001e00b401485cf100e20244098ff9109e1d8c3e5821f0392008c6748279004e00ba026c1c5045a43fa011c7f1109e3fe401680290046009c09180e70ac1009e1658631176d008e01480f300a6132c4a3400b8096182401685c30c4e0e2c01184871d02003c02e809f001605c4026804f043220cc20784110b12114442682b50be6142c292863e804700b401480230b9e201c4048813109e1d8c3e58ce904f2009c017c10319ed008e01680230b9e201c4048813109e1d8c3e580270246219c5ad4027850211641658493064e108c4338c048047173c4038ff900522ebc1978cc4801f3a04243805d004d002e1c585c30c2615ac0168029001e002c04f905302e20e3c10184870046110c223802f00be351c2e78371100e20243a187631eb209e46d48b8c80bf33846758b3d199a2eb42fb84851d9d00be04f821f039200b40058171071e15ac829838b0c1200a402f85cf100e20244098ff90fe21d8c3e5808b09c219c4017408b813e087c0e4856b0016414c01686270c260dc4291808b0be5017e1c5809f005a15ac102802900a60dc43a18f5917fa2e1c6008bf917ba017c5814053805a08140148bab19aa335c6648b3900be311a011c609244e014c09d8022820f0eec20b840681df057431740c588be1c3c23c80c521921daa06fc327146a494462c40c980522cfa04dc73f19b900b62e4802c80d7346c1aa8cfe808f11640ac402d805a026c035863b1acd00b6016809b007601ac0238a4f144236ec42d87cb10a61e5436d84830e1e284c81480cf147a1b9416f83b3054a062472c83cf1cad026e023802d0052026607780de80d7041c01680470136032492e823324be48d40c6806b0132158c28b85790c2a17dc31488071012213c3f685f11b4e164c0a284ad0b96223a083c02d008e026c064925d0466497c03580990c2a17dc23586470be219246d3406b81360264023802d222a08cc30a85f700de0f8c0358628813700b404c8047013603562e18232813718542bc809b147e48d40c68029053a40a4077803b0bee0b7c1d985630c5220243f68595103e14c47ab83d71fa1026e077803b0c2a17dc23c845905be1d7204ccd3f0132011c016809b0466032492e409b8132011c01681070c2217dc01d90290192033c92f906301360352083c02901bf122c115923524d640a4037846f020e0c3c1e54099808e026401640d5942e28940508a368133026469f409b805207c4819875c813300a40f886130bee03bc16f8c1d197d021664f80d5191d011e04c8d31013200b404280471a6d02162fb8099005a026c30981f5010a037c67e84a719e5037e2fb861303ea34fc2f888590f7e0bec3144085813200b404d8085191e0264016808503ea0356652849f19350266016809b010a00ec0fa804708b2418c04c80d518fa30f463b8c6d18aa36ec385831b0776105c0ac885506ae101206ac08501aa32ca04cc02d013217dc0fa86132052033c639855b01b70dfc3144099805a026406a8085008e32e204cc09901ab021401d809b2052033c0a980a1860a0e4c22c841703121f0c3ca8331103d026604d808503ea026204dcf3502a212242f08ae908860f1c310409982a632fc24f8cac810b442c3b9812b0bc217a40f281e10136052c06a802680fb0e6c2c7403d80523132016c07d005a00f49288c7a807b00b401e8a4c80fb2dcc016c03d0bee01f4016808510ce1d8c4048883147d021604286150052289c92a8c44810b00a40428763101217dc4418a40805b01f42fb803d005a00ec43387631012167401d88670ec620240ce85f7110619cc764890e805b01f42fb803d0132079c050861501b6219c0ce876312c22024211862f247a00b206dc4790c2a17dc0148147093a158c76783a3247a2f72050c5f70052021405087630f86202444187170466285c2528353140d02662fb809901b621bc43340db88f217dc01481471302313204cc5f7005202143b187c3101202841658098814300a45169251189d02164338a2d0bbe313a03ec08500fa00f4050818516b902862fb89e30d76274a042c07d014200ec22c85f7007a184c0428fc10b1d028623a8479166d02164f189d1063a274a03ec03d222a08cc2fb8613007a122c31688130f96201c42780851e6a497c0f385e100fa2c6c4ec923d027e10440508b5302120dcc1cf80da80fb2c94014803d00fa079c309862d10261f2c25280df08f2008491e89ce81bf12940f3923d162501f603e8b16810b17dc01481e301d201f416589d70a3a2d3a03ec9d51682050419d403f882e131201ec085007e01f401e85fb0d7632ca01ec03d1e6a183c042803f00fa32d463e828f1a6500f603e803f010a088c01d8127007a34cc0978c9c807b496c238803b007a04c420b80de8263185492d8471098900f665a8c7d072600f2093c03b01ef088c07b8d33193a04c462f40f7844603dc6b08d0b18ee059465740f79ace025406fcc55063a324a04ac5f11fde0b2a042c07d16e500fe03e8029222a00fc3b9812b10be07240f281e1010a17ec014809501ee037c6858d4d18ee34b41f6812681bf17ec06f8d3302de)) (q (ReplayFast.packedGroup 6 0xc240718b6b0d1a201c29d8431064d036e0298b6b1702000409483171669012e06d8b3f000240745b5804b000203945c083271b56170c5bc40db800200f457d40d9890e48e206bc2910945018e28884d8802b005403140d3867a2b9a066c66315cd02e602c80d6816708b425940ad862a0002053c205017100c61e6803080130f34004402b879a00aa02cc20500b1022e2fb857480e711d432e4063803a052a029d01d000100f6094803a8033159c926400f88c217dc0ce800b8c2e02ca000c00b000248d4814818d2446033c0078d310b96014c68f400b801634a4007c08b00e6018c0078617007a029c40987cb05960062053c5f90c5e159c50a401990261f2c403884f00e61164031800f007a029c00c8a16811700f40058c7280e700a401e8c4c80c7170c031855b0002003c03185f92052033c30b80da80c7000481492350292488c014800f08ee185c01e800b049a31246368c6f0bee017c0858c53084609d45f1400f807a003a027c615009d014e2fc8565095a014c40486290bb6176410b40538f761fb42ee403d8b8600f2025c5f9011500f601e802d0016268c5ec847900421f243df8111179500f62e4803d046600b47ee845b00c6002c5238001009629540298a4c8097291c118804a80c7002c523802d005227dc4f58479012a27b43ae9045071e27a419289e4807b172401e40538e1e089487e8716807b00f4000800b005248d4814814900a60d446748d6b0352116c409853b0f96054c2528275185d014e23b845b0462014c2fc80731b56054c13a865d2172018c1ce8bf480e7116c11890b9019a0e7413a8c3480a713c4025c04b0e2e3542025c8130f9619446af8063195900f60168bd3001600b42758fdd17b218b423c845b100e204c42787cb1b4e17c432884950da22edc5d2838f00a5002e025800b007a1724698876f1a7d012e016803d1781002e01e800b147d00f62e4803c803311dc0148297100e204c29d87cb141a12541c7801911f2282201ec02d009601cc05680d3005203647fc87750f82216401e8459189900f694480a7082e00f206cc02d009601cc0568dad01a703745cc40ad80e6012c01688071ff236b45cd40a788ee12541c783a3057e2f9c64280d918b101ce025800b1429012e02589a30b92002c52680010016012c11885f700e60b7c0318a5480e717dc23b845b1c0a42a43e0802f14a9013e23c810a8097012c016804e80d3110c124404f8b922f3a025c02d001607a4014800113ea0e843058baf0b8611bc2fb845b0c2608cc3178deb1012204c21b87950f96125c0259013031a0f546ca404b87ae064c40f402388820e12005d2370003012c0058613004617ec000810f0052333c69f848500e6133c433855f1a62171c68f404b8016029a012c5f90695008e5ad800b8016012c2fd8001021e10ca005c00b001f00b45cd400b8016012c016800e8017012c000800b021e17ec219400b809600b4012800b004a013c2e48022804b00b45cd802d0c2600a45d785fb004a034c3e44025894a0b2c3098bd9176e2e3c01280ad048d012e03486170002043c23b82510eea21647fc87c100522cfc22c82cb2512108c0258477092a04941c7832717020366192922e818b159c07740738ec21d8c017910c804b17ec111862f1012204c3b187cb0c660314654400fa4a227d2000c001001e2d6c6329251147d003e00085c9005a036400783ef142a00941798a22804b0fbc23b8029149a29545158867033a01cc3b0890f004a037a007c5fb005207a45d78613001e18ba06cc9e100d22c942b183a108b615ec85440c98bf618b4055c8071ff23c1465140a7805a2f0204dcd4b0266329a049c5fb0bf22bd2000c5c90001022e07e81a480e7117416580930f81017e20b8072809b0d6459a4023805a01a433c890f033a2f3a005c1f91749000600580011d8e00b40148bc10c2e18b440487630046013462f88671889013639f81f31a460674665402396b6002e01180011d8e185c02f804d0c5a20243b1886710261f2c112800b18f61d8c22c8239046e1cfc0628d5280bf3b1c31688090ec600a4064809b1899008e016805f0045003e40488130f96003a034c02d15f5013e0168022805f3fe442781fa80030004016804f001615fc7f3862d10121d8c017400b8aae017c30b847700d217ec0c5862d071e20243b1800a80d315bc026c4770c2e116485c862d0666042c40981c9082e108c3e5804c80bf00b40ed8afb17b2185423c904501c212a40fe86d1071e105c5d28bb700a70534186404f805200042ab8ccf005a03242fd845d0046185c85c862d071e20243b191a71951008e0148bae8017469c24d40018016173c40487630002008c017402795e6219c5de4023801600042e788130f9620240168459004611dc9448495071e009a026c477024a012c08083268097036457f402782ee05e400b80a9015643ac7d383d91e51008e0ed800f15f500060148ccf0b9e201c7fc85c300023e8c7c18fa70dd219a437d883f0f6600b47ee8205005233a45d78477065e2cfc21582e50315003e3b1822310ce126c8388b99018a2f42005c02d0b86189c30980290c12002c01185cf1012204c3b187cb001e00bc01380f502d6149c053804d043d00be5ad88671a61009e016867908b21254249838f084605c40548391058a041403488670cba) (ReplayFast.packedGroup 6 0x2860048a551b5628d41e0800d10f600ac240802908ca29242fc91f5149a1c5c2bc88091fb2449c6cc83330fda1c1438486d50236045c0ec83fd087a164a039c07301fa028408181010d1200046208aab034a0b2465141018ede32cc0d281050bf62cd40808aab020f15046514105890a260c0298aaa820732fc050c0fd02c603f40398cef0d8a17ec2fb8b811ace040457580a11a7d03f607e8a22820306bc00040fd82662952039c07301fa32fc65685f90ed903f600989491ff2201c01280591aae2b6438b85c91aa101ce5118a3f149217e452a8a2b08b201ca07dc059139103de1938a3519f636f46834071864e2edc51a83ef19f5010e232804300e20f048a083370c3103d62de8ce881e7001455940efa0860002072c3a11735038e2de823281c31da400040df8ec617aa06ec9c907422a8a06bc94d1a61004e00980b5000103360008a9924aa298a064c3f5147902f63448000816f184430a8ae4815b3fa44338c7c8153159c5e540a188b2109422b409f88b2108c1d1848e81370eb420440979aa6350c309855f0b2d02362e280ba80f717dc2b284ad0c5620243f685930b220f6c7ab91ad1f1d01d60ca819916a901b691b805880af0014025803b156600540e980288097005491b800500962b3c53780150c2200142a688130f960b2c561901d154a0a3c2528aad03be2a4a026c31d1545012e0028acd08f211643878611000a012c53682230bf61534254818b208a20243df838f0da21d8c44a907106060f4421f404b94da15344038725155500f691b801580b200145668005001a0164559800500b22b64002801300b22b8c00a800508b2185c02c805f1a8217e400a8005007a116423b861700b2133c31790a9021e201c409838f1ff21f2c31892890392108c5608b59152100fe08f8e8e807b001400a805915b202dc1674015800a016453e803f007a0014006801300b204ac88585e10bd200543c28773091608a4237923501ae073c02b804b00d900f60028059007a00fc026807a807f001402c8a7d000a003402c80751566001402c8acd000a004c02c8ae3000a00fc0af812b00b22b64002805915d62a8c23c8095011a2b0434b8a90807f25b41d5848b02560c241c1869b04560014009846d007e097482485e10e29021604a8a6080cb001453e404b875a0eac03287730fa235040e4829515660e3c025808504e63d5c0b69028810b2a345498a87008e2a1203dc00500b200f400280311ca640a491a91fb019e025c02c807b1a82063c042409788de1224175408580b2184c066822080f72a9c5628ab901422a6a036c06120fe01b432586cf038101d60028075055a001402c80b90c2635044384075800a0b3a026c0051d0e01d4032801300b240a4067804d15522a7c0508abc809b0014743807500ca01640268aea80eb0164566404d955619540238ac080972a9454f8a99020e2a5a01fc3090d6e15da01ec031007629d201cc6a717490016000803d06120eac07185cb0072185c02585fb000a0bec31788090f761d8c2e48001007a0eac118803f1a4234cc0728d2b0ac2367c026403f8072185c02585fb000a0bec3178807109e000401e843119f6170c081403d800a00e402586170191001e2af8ca6800b0014003800100670eac07940078b96001401c800106120eac30b804b0bf611b42b684dd1d4218bc08788090d6e1d8c6548633019e06342a7834702ea02a404b809f057a15748ff40058b9600e42e4803f007a144423b804b08ba185c2fd8223015a3a848c9862f100e20247fc87630c6232a431980bd0066001c3a4800521e21c3c4d8403f80f6172c02585fb0c2e18bc40487631952033c40987cb1dc218cc4038ff923260e3c750810f0ada05d4054803f1e0a069201fc45d0446067421183d1185603745f7403d8abe026a01cc053007a2f0401c803d0b9600041d5803f24ba043c035cca31a7e0c6c694403f800217241d5804b0bf600fc042806b1a7d00fe00086130b920bec1d5804b0bf6088c92f810f0c52037c403884f01c234fc387899102ad00f600080390756012c07785cb000200f402583ab071e17ec26e85c9007e11d43098ece8073000401c8129178200e403a800101e70c2407140758072172c2e4800108da012c2fd84dd0252184c31788090ec632a4067854f0d722f3c5e2804d179500fe3098597196500e601c8bc10072012c2fd8679174a1a9c8228bd88073000403a80fb0072170c01f8ca31a7e012c2fd806b86aa347a01fc613000200f402585fb01e6418c07a803f00d503d6831804b0c26118437285fb197203d41a28c9881eb000404a863480eb012c03a8bc101df17ec5d286a717b203bc80240758b9601d2042c085193901d62e1856d09ba184c07a80f7009617ec2e4904b109e048c04280751a7d03de0258001007a11842fd848924be1724087862901be20240ce87630476033c0bd809f02722ba207ac001007a012c07990630bf6184c2cb84c5082e17240358c9281e7184c02585fb24be079c31688090ec618cc0c6821f013e04e40d540ef8ab62f2a075c3d101b9039e2a5811d02321edc1c085a70dde15f2072cd2b087234ca070c4011a55037e6998c9d0636348a06ec4830e1e2e0a06dc459072e485a026c565038e12b4895404b809647ec000404b96b6036c57d804b00022e0402684590756))) (q (q (ReplayFast.packedGroup 6 0x116430b80391c361b4423b8045000e3a3c0878e2d0d0e0724250823e804700ac004842508b24a243e086170072386c368804508ee3a3c08786870392072c2a0824b00b2001c344823300e238b41258b71094200b41db8023047d00e602280090056150401c40518ac62952022c00900561094022845925121f243df87c1005e173a022c0090c2e00ac212845925121f243df894d1acd00b64278ff90c1617b471c922f021e07243688e2d094201840288078805700ac022802d027a34fc00485bd00d208ca016c045005604f40418689046600240168d3f18ca117c30a80d7101601fc4068563000e122c4b98cfb1a6211fc20d83bb015e17dc8228529011607240ea81cd0dae1b4c3838d8904ee043c284830701a2030a041c0451a7e0024034c3fb02a50116015813d008a038c022808300550046243860b054e004420680ff036e01a2041c00900b2001c237897b06d201942b185cf101601fc0e086c3227e004402d82b5182a481c109406588de002402c85a3045240a491a81c10a56189c2cc404d984607dc243860b027d01160048205000e121c053926b0b5e48d2016c009178233ec37a8d30805700f451f4013890e026a004c009027a004c80e804d00ca11e4016800d01ba00ac6bf90808057381401584948027002409e801304660194026802d001a034c02280830bf22ac404a8ab8810711e4269870b158101160168009027a034c0268065001a020c06e8ab3016e0112041c083005a002409e80d300ca013400380b3061602ac05bc5f915b102ae30a800d0c5e204c3e58ab3012311e404f8a90810700b4004813d01a601340328479001a001c04180dd156611644db4083a052121c05980ed056631a457c8a7c802300441e9923c80cb00b45664057818e0194562404d95d600b6004802d009a0384048808300ae11e40038001006e02a405585c909d502ae0038001006e00fc269870b09aa2ea2048c083000e000401b8229201e2eba041c057007e001c0008037027a02540388057000e000401b80a90b6211e40038083008a1b441d18e4b171d02065dd905d00cb02040884057800e000401b8bc0809b00b40038001006e2f62016c0e10012015c01f804d1b5600b42fc8d0680af002402b802d009a00040038e4d02ce12142fc813d24860f8c840809f19b9015e00484f50059013627c802d8eda23dc016403b9a5633f42b382f6805b089401f80910ac6044c441843b10d2201c01685071a5500b63f186110f6e169414d4009807a0022015c459152900264e48001001213545154009947e17240008007006e27d40008007203a291c01f8a55012a1164308802b0ec60f8c3178891100e0e3c47c80f6800f00b4003803b00ca013429787c30ec641b4004810d0f81014e732906c801300b402c923700ca00b400480070076288c2b180530b9d00b6016803f00122aaa01fc001000a1a22016c0091556172402b803f0059015e004805701de2aaa02bc00900ae0384555405780ca001c02b800913ce18441f1862f100e15c43878e0f1966086c6564065801232fa029c8130f9614bc651404d8012328a01fc13d00122aac05e8009000e00ec659807d166900b600480070076015c4e9807d144100260048163005a0024003803b009a00fc6dd885b0f9614bc5ad404d805a016491b802d0012120c003803b0db6369c42d87cb0a5e28fa016c00902c6001c01d8009005a019402980b7203a0132029c00700760024029800520e6185406580ab08a5032e18b89dc80cb120c032855114c50196002806520e60d542e38a38818b2d6c0b08d28816f005407d40ab8446116424188071012204c3b187cb20e21254075849280cb0014000868913b201f451e402d8012058c004800700ca00f4344802c80cb001c02b8064805b00b44de831d1385019603286e5001215c41f186c080cb03844e440398b7a35aa004c0390012001c01d8d3f04f6056a01cc009000e00ec01c8d3f02b61f0c3b183428073002402c923714a9006600a8018806316f457240098012014c57540098012001c01d8015007201ac00086890c22019405580310ace357a055c01514a9023e52789e300fb037c4334065800e00ec004806500d700e400a801314de2b6c4e580b70189019600a80070076000434486110033006452040398bf617e45b64019802a2d747a88d2b0bf6006424d4009801203bc575403188ea0482004c00700760024018845901c22b7c2fb80cb246e272a018c769005a2b3a004c0070076005400982330c22002400a8a410a3e01aa004c45908ea138c00a807d14a9001e0038031174e1854004800514e606945cf8459084a00e470d403f8e6e41b2018c009000a00c40038baf00ca00fc30a800717821b6c16640658012001c032403f97b2001e01f80fd020202ac0d28617020604142dd8ca3011e1f243df80070b9d04160d28c9f08b2109444c8e1a8207041c0d240ab815617dc65940ab890a32cc30b81a5129a13bc0554101807e00240028aaa81fb32fc01fc133001200140188d3f014233bc240861708b2109401f40a1800a2baa039caf515e2159c12b402b8c2e41d2012c5fb0bee2dd2004c0090ba627d4004c07300560024050800d004a25247fc88070e2e15a40808dab01fa00a42328d07210a3542080c00d1ace171c6a540a180e6028407ed01d0051) (ReplayFast.packedGroup 6 0x2b02005c0270016004c0088009000e006c1938235001e222c57d400f80122de2005c031005a185c11285fb08c2003c005862d033606440158806805b00440098031005a002401a85cf004614bc01787c0806b201c4098ff90f96374c2978b428063004c0088617000a00e42fd8461001e002c3168195100e2b0c56f8ff9065e00c2009c011004e185400982230bf61184316880710121d8c433907103360644015906d000a001c53e804b12d22b8a015c84f1ff21c3c24285ed1c7248bc355826501cd006e0028009000e295c025888b14d5004e00880070012006c009896916f1004e008802b006a009c004802308b214bc21287c115f644fc00380150c2a386c368850b1ff211e40198e8f0d0e004c08781c90a7a105415a805b0d9212ea00dc02b006a004400a80070066009c30a8009003604ac0ef853d0046116429784251c361f243df85cf164a2c4413985451e31006e00d8035001215045ad402b801200440028027004615ec0154035802200b60028034804f004401c85fb00a6028200dc00915f5006600489e08023006c00c8615002200242e480270bf618b440388091026213c3b187cb20da00b492a8161007a03341658a96807b1a242f8901d157100b64e182cb1381009e00c8011003617240168027064e038c1fd86150012298404a80cc805b002483989b909e62762013c689004e40740048059010a015a013c00900a226e2012c8071012213c3b185f101ed006e00d80190c2a002401380250bf618b4404876320da0ae42fd86150c5a20243b19071093641b440987cb0f7e1184111870f137a270c23c84a91c0a0f4418c843e804b006400d8025004e00b201ac00914d900b6004802308f209ac40987cb0a5e008452d40278036006480e8059004e03ec0b08ad8804f002402c80b90056298a012c00920e600ac4ec401b8b920042001c6d1071e000a00cc039003600642fd8025006a1454013858d154a161c62d40278bf6272c2c38a368033000401f86110a9a202440987630f96002480e8019059634246de8a36803700e400d85fb004a00d4013823324ca00b41f78048805b272c2a989f6804f184437689cb24aa2a92012c0090d121bb480e806a803700e4000803f0a9a20243b1901d14aa0ca46af40118012006c30a8011004a00fc013802d08b200f43b5804f0f9209b4839403d884a1482016c00900360044012803f017618540138689005a002475f807508363c8a016c00914c500960128095005a01f4687402d812a0c9a012c02500fa15340b48806804b1854004802d004a201a016c009017d009642780e88023006c30a8009002200fc013802508f200ac119907324ca20140ed40278d1200fc00485fb0c5a20243b1906d20e2219c051925515390096004857f0022006c30a862d004a1854316880b00fe20243b1803f0012001c1198a6324ca01d40138181090a02c41538b04804b20243b180090191004600d86150022009423c901d000200b4376807d0bfa062a016c009000200ac2fb907304fe29a2015c47908b218540048007009e41143ae84250cb21b441c7814c804b008c03e8d30804700245ad401b801200940118459007a006c01f86890a2a011401587630f860b2c0168ac2808b002402a8b4e8037116400480250c22006c2398344807b008c22c8009004a00f401f868904664994022802b0ec6202431686171fb6012653f8b9d084a1632022c9e3164e030457e403d807201f46b3403980122e0201ac00916ba29049288c66804700240128e65004600245c0802b8d1200fc004802520da02b44e5402380120094308862d10121d8c2b0401180123b1c00886150c5a201c4048813109e1d8c3e5802308b211e4027904508461b4401585f101ee11e422c8495071e0164003814d000602444dd400381b20ad4243800100ba11b4184800320d612d41a68049069100ae02c8009007e1a2403b40238022002476386150c5a20243b180c50191006e0048b4f00fa3442008c00900b201ac01f808f1d8e184431688090ec615c42e5801100360ca404b401b80b20024035803f0c222dd45b6857900f500460048b6500fa3512004c00900da00f40718009006a008c0538235198a00ac01c804d006a11e401e8045004600240538059000e158c2e788130f96006c010801117b900ae01c804d006a11e401e8045004600240538689046a331436380070012016460c81a700ce00ac030830909160acc2b1838d0b9e1b446e18806807b00d430a804d08f200e401e88130f9600840048023014e31340048051a03a0162026c009014e008c6674045808a01940714045806a00e40048615014e008c671894d0012029c01188071ff22b2c5d7403d8046002405386f28073008c00480a7145500d60118009014e33ba011c00900b248dc011402b825a38b2011c02b006a002429787c90f7e173c0788022806b00ac004842500b2407402885cf10261f2c24b824114a9008e01e800900461854015852f0f921efc4a680350b9d008e01c80090056008c5ec8007016a116402c804d00a24204417802c807300ac22c8009084a08cc3088d670bee06644a6810b1012202c40984350f5201fc3e5847307ba084410a849703920b6461a800900b2001c80e923d005b029c0cb8a36804700ac00484590c2e072c0a9800900b2008c07c802b084a)) (q (ReplayFast.packedGroup 5 0x2606a9243000233b400180050012006c00c80990002003400a80e5008e2ed200ac00108b2186c00a40198002002401b8bd70006006400dc001000a000c004806f003600345eb800108f2098c3e0817f1905006e000800900de0014001800d17ae00047268c3102260e8c2118a008033000422c861d002b017c68b400980020024008809d001900460008cec8013000465d800d00220e6c00483b3000238cc3728f788013000491a81a120520e6c23a876901da38cc002861b008e1c6c42d87cb01b6004c004832b1a09004e0008c308023000469e800100221f54631401180021da41958d26801f00045eb400d8002294a005c001197500260f5817c800f00046b14005800235b2001cd3b0003002c00784790002003401f80090bf6117400380030be21c2c429885b09a61d8c3e58ca9029e1252001c00b000e0004014800d000a000c8b2901d1a0e0f2407b4007801e002422e85fb001611e40008029001a001c1848005007e00442f8885310b61d8c3e58ca923961254067841d071e4054502401180020034002800322ca28d2004c00f00160004006803f002600442f8885910b61efc3e58717022213f40008029001a002480e8b6703662c22009c001001a001400c400f801e008c2fd800b000200a400680050006459401f8611203a060c012862e801f00040068005147d002e69f80390bf60004006803f0c220014014901d0016357c031828c80170004006800514a9000e00180010052004c80e8001001a001400785fb001600fc00a801b015201c438584ec80370004006800513e900560058001001a00fc002808113dd004e000800d000a003c005803f1b5601c2001c00b0002003401f80050052001c004801315e62734001901d08f2024c039401380020034005803f1b560046193800f800200340148003000d002e0008029203a2f6401c85fb0002003401f80050052001c001800b00762902005c001001a001400740038166010a000c0110c2a000c009800b199e117416a8ce301ea002c0038001002a00cc626801b0006004c0088ccf08f2185411a818b198a077c2eb401b8016000c5d780130016154c6674003801603cc000c01300160004677861500364954158901d18990006009803f0a9a202400187630002002c80e8ccf1b7a3372001c00b0026000401f854d10121d8c0138807109e17c46628611000e289c23c901d0006369a013ca2d19a236f480e8cde8037002c51540038006062a009c00b00122cfa008c00b19dd003e1f78a548017002c2fd80270c2a18b4404876310ce41b440987cb100e213c0098011000a003c2f882cb158e16f4564400f800a) (q (ReplayFast.packedGroup 4 0x6a005c01d002100260008021000a170c013801f001a17c442d87cb00020084001802905960042000c01d00220004007800308b211dc00f800d0016002400c8dc91b5a008c7fc87c1203a0052005c01f001a0004007800308ee0074008831f0049000600f800d002e002c000802480170014005861f003a004400f800d000611e401587610ec6213c3e1871b013e00543688e4b002500ae00e8011002e0064433802e8017007400880170032118400f800d000a002c0158002802f007c002801d0022000c0048479004a22843e0884f002e0074002801f000600240088459004a109423c88a10f82213c3e2807f08de122491a926b24ca063430f82331c364864368823d0b5e3e04191903b222e0e3200ec029006900060008089003600640148011032a08140018425011a3c8a000c029002200042128002802f36ec0054001805a004c00c8029002206541028f231d5e010485b81bd003a005c1e38695001604f409a811500021b9478f402d803200a40088195027a08141608427010e00b201ac01f001900ce04480a4806311e4303402f8b92001a016cf231d5e04dc381402b8b6a166a000c0011c65007e000801e8053000404e4027800235a2012c00115cd008e0008d5a8043000468b401b8002352200cc00116f9005600080211905) (ReplayFast.packedGroup 1 0x1a8009004a0004010800b0006106c23988a10f8a01fc22c800507f6009c30f80310b7a001c0cc80330b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31962 : (runProg 6 (evenMask 217) (s31962,get4 s31962 0) p31962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h80 h103 h108 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s31962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z563,Z4790,Z563,Z563⟩,⟨Z1380,(R Z5351 u127 127),Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z147,(R (R Z4036 u56 56) u120 120),Z147,Z147⟩,⟨Z908,Z4937,Z908,Z908⟩,⟨(R u29 Z1567 29),(R Z5498 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6594 u123 123),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z293,(R (R Z4300 u56 56) u120 120),Z293,Z293⟩,⟨(R (R Z1041 u92 92) u116 116),Z5074,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u108 Z1859 108),Z5673,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2971 u62 62),(R Z6984 u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,(R (R (R Z5189 u56 56) u120 120) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5954,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3495,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z618,Z4819,Z618,Z618⟩,⟨Z1421,Z5383,Z1421,Z1421⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6341 u16 16) u80 80) u123 123),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z179,(R Z4120 u127 127),Z179,Z179⟩,⟨Z941,(R Z4961 u112 112),Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5537 u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2644,Z6736,Z2644,Z2644⟩⟩,⟨⟨Z321,(R (R Z4354 u56 56) u120 120),Z321,Z321⟩,⟨Z1108,Z5096,Z1108,Z1108⟩,⟨Z1948,(R (R Z5716 u96 96) u127 127),Z1948,Z1948⟩,⟨Z3318,(R (R Z7173 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z486,(R (R Z4679 u56 56) u120 120),Z486,Z486⟩,⟨Z1215,Z5226,Z1215,Z1215⟩,⟨(R Z2187 u122 122),Z6034,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3547,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z718 u80 80),(R (R Z4858 u96 96) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2499 49),Z6418,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4174 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z989,(R (R Z4998 u56 56) u120 120),Z989,Z989⟩,⟨Z1760,(R Z5587 u96 96),Z1760,Z1760⟩,⟨(R Z2757 u56 56),(R Z6795 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,(R Z4418 u127 127),Z356,Z356⟩,⟨Z1137,(R Z5126 u127 127),Z1137,Z1137⟩,⟨(R u39 Z1983 39),(R (R Z5757 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3357,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z508,Z4739,Z508,Z508⟩,⟨(R u93 Z1281 93),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6106,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3614,(R (R Z7516 u92 92) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4909,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5458 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R Z6498 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,(R (R Z4239 u56 56) u120 120),Z268,Z268⟩,⟨Z1005,(R Z5042 u112 112),Z1005,Z1005⟩,⟨Z1822,Z5632,Z1822,Z1822⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6886 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z383,Z4488,Z383,Z383⟩,⟨Z1165,Z5150,Z1165,Z1165⟩,⟨(R u39 Z2037 39),(R Z5842 u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3451,(R (R Z7411 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z539,(R (R Z4764 u56 56) u120 120),Z539,Z539⟩,⟨Z1341,Z5317,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3675,(R Z7688 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z568,Z4799,Z568,Z568⟩,⟨Z1400,(R (R Z5359 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6310 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z159,Z4065,Z159,Z159⟩,⟨Z923,Z4942,Z923,Z923⟩,⟨(R u93 Z1591 93),Z5512,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6622 u123 123),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z297,Z4316,Z297,Z297⟩,⟨(R u93 Z1070 93),Z5079,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5679 u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z3016,(R (R Z7069 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z447 65),Z4596,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1198,(R Z5197 u96 96),Z1198,Z1198⟩,⟨Z2133,(R (R Z5970 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3501,(R (R (R (R Z7441 u16 16) u80 80) u92 92) u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u109 (R u93 Z654 93) 109),Z4831,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1430,(R (R Z5399 u56 56) u120 120),Z1430,Z1430⟩,⟨(R (R Z2456 u44 44) u64 64),Z6354,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z184,Z4130,Z184,Z184⟩,⟨Z968,Z4973,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2652 u60 60),(R (R Z6779 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z332,(R Z4378 u96 96),Z332,Z332⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z1956,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1956,Z1956⟩,⟨Z3323,(R (R Z7194 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z495,(R (R (R Z4694 u56 56) u112 112) u120 120),Z495,Z495⟩,⟨Z1228,Z5235,Z1228,Z1228⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z3564,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z722,(R (R Z4872 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z6438 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4188 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z993,(R Z5006 u96 96),Z993,Z993⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨(R u126 Z2777 126),(R Z6812 u116 116),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z363,(R Z4426 u96 96),Z363,Z363⟩,⟨Z1143,Z5132,Z1143,Z1143⟩,⟨(R u39 Z1990 39),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z3372,(R Z7337 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z512,(R (R Z4747 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1293 93),(R Z5280 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6122,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3618,(R (R Z7582 u92 92) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4914,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5464,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z4256,Z276,Z276⟩,⟨Z1009,(R (R Z5050 u112 112) u127 127),Z1009,Z1009⟩,⟨Z1830,(R (R Z5639 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2895 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z391,(R Z4520 u96 96),Z391,Z391⟩,⟨Z1172,(R Z5160 u112 112),Z1172,Z1172⟩,⟨Z2048,(R (R (R Z5853 u56 56) u112 112) u120 120),Z2048,Z2048⟩,⟨Z3456,(R (R Z7419 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z545,Z4770,Z545,Z545⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5326 u127 127),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2319 109),Z6218,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3706,(R Z7770 u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z4804,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5366 u96 96),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2383 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z165,Z4074,Z165,Z165⟩,⟨Z928,(R (R Z4948 u56 56) u120 120),Z928,Z928⟩,⟨(R Z1628 u64 64),Z5523,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z6666 u116 116) u123 123),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z4324,Z308,Z308⟩,⟨(R u93 Z1083 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z5692 u127 127),Z1924,Z1924⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7074 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z465,(R (R Z4608 u56 56) u120 120),Z465,Z465⟩,⟨Z1202,(R Z5207 u127 127),Z1202,Z1202⟩,⟨(R Z2157 u44 44),Z5990,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3512,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z671,Z4840,Z671,Z671⟩,⟨(R u29 Z1469 29),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6378 u116 116),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z188,Z4142,Z188,Z188⟩,⟨Z972,Z4982,Z972,Z972⟩,⟨Z1730,(R Z5567 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2708 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4386,Z347,Z347⟩,⟨Z1119,Z5109,Z1119,Z1119⟩,⟨Z1966,(R (R (R Z5734 u56 56) u96 96) u120 120),Z1966,Z1966⟩,⟨Z3328,(R Z7227 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z499,(R (R (R Z4717 u56 56) u120 120) u127 127),Z499,Z499⟩,⟨(R (R Z1249 u96 96) u120 120),(R Z5247 u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u108 Z2217 108),Z6066,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3581,(R (R Z7479 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),(R (R Z4890 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5443 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6458,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z250,Z4203,Z250,Z250⟩,⟨Z997,Z5014,Z997,Z997⟩,⟨(R Z1812 u103 103),(R (R Z5607 u96 96) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2787,Z6821,Z2787,Z2787⟩⟩,⟨⟨Z372,(R Z4450 u112 112),Z372,Z372⟩,⟨Z1147,(R Z5138 u96 96),Z1147,Z1147⟩,⟨(R u39 Z1996 39),(R (R Z5798 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3382,(R (R Z7399 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z518,Z4753,Z518,Z518⟩,⟨Z1310,(R Z5297 u127 127),Z1310,Z1310⟩,⟨(R u45 Z2298 45),Z6138,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3635,(R Z7635 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,Z4922,Z883,Z883⟩,⟨Z1553,(R Z5476 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6550,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z4265,Z284,Z284⟩,⟨Z1018,Z5061,Z1018,Z1018⟩,⟨Z1845,(R Z5653 u96 96),Z1845,Z1845⟩,⟨(R u49 Z2908 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4535 u96 96) u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1179,(R Z5173 u112 112),Z1179,Z1179⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5879,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3463,(R (R Z7424 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z554,Z4774,Z554,Z554⟩,⟨Z1360,Z5334,Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z6246,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u108 Z595 108),Z4813,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1415,Z5373,Z1415,Z1415⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6333 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z173,Z4096,Z173,Z173⟩,⟨Z932,(R Z4955 u96 96),Z932,Z932⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5531 u127 127),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4332,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1098,Z5090,Z1098,Z1098⟩,⟨Z1940,(R (R Z5701 u112 112) u127 127),Z1940,Z1940⟩,⟨(R Z3234 u64 64),(R Z7084 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z475,(R (R Z4659 u56 56) u120 120),Z475,Z475⟩,⟨Z1207,Z5215,Z1207,Z1207⟩,⟨(R u108 Z2166 108),Z6010,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3536,(R (R Z7453 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),(R Z4849 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5420 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),(R Z6394 u123 123),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z192,Z4152,Z192,Z192⟩,⟨Z984,Z4993,Z984,Z984⟩,⟨Z1751,(R (R Z5573 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2734,(R (R Z6789 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4405 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1128,Z5117,Z1128,Z1128⟩,⟨Z1972,(R (R Z5742 u96 96) u127 127),Z1972,Z1972⟩,⟨Z3339,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z504,Z4733,Z504,Z504⟩,⟨Z1254,(R Z5257 u127 127),Z1254,Z1254⟩,⟨(R Z2241 u123 123),Z6086,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3594,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z773 u80 80),Z4905,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z6477,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z4228,Z262,Z262⟩,⟨Z1001,(R (R Z5025 u56 56) u120 120),Z1001,Z1001⟩,⟨(R Z1817 u103 103),Z5618,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2805,(R Z6842 u116 116),Z2805,Z2805⟩⟩,⟨⟨(R Z378 u16 16),(R Z4466 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(R (R Z5143 u96 96) u112 112),Z1155,Z1155⟩,⟨(R u39 Z2031 39),(R Z5806 u127 127),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3422,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z525,(R Z4757 u96 96),Z525,Z525⟩,⟨Z1323,(R (R (R Z5309 u56 56) u120 120) u127 127),Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R Z6162 u123 123),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3644,Z7643,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4031 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z901,Z4930,Z901,Z901⟩,⟨(R u29 Z1557 29),(R Z5489 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6570,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z288,Z4274,Z288,Z288⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z5068 u112 112),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1851,(R (R Z5658 u96 96) u112 112),Z1851,Z1851⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z6944 u16 16) u80 80) u123 123),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1183,(R (R Z5179 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u45 Z2084 45),Z5915,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3488,(R (R Z7430 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z558,Z4784,Z558,Z558⟩,⟨Z1374,(R Z5341 u96 96),Z1374,Z1374⟩,⟨(R u45 Z2331 45),(R Z6270 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z564,Z4792,Z564,Z564⟩,⟨Z1381,Z5353,Z1381,Z1381⟩,⟨(R u109 Z2360 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z148,Z4052,Z148,Z148⟩,⟨Z920,Z4938,Z920,Z920⟩,⟨(R u29 Z1568 29),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R Z6606 u116 116),Z2575,Z2575⟩⟩,⟨⟨Z294,Z4313,Z294,Z294⟩,⟨Z1042,Z5075,Z1042,Z1042⟩,⟨(R u108 Z1862 108),Z5674,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7038 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4576 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1195,Z5193,Z1195,Z1195⟩,⟨(R u109 Z2116 109),Z5958,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3496,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4822 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1424,(R Z5385 u112 112),Z1424,Z1424⟩,⟨(R u45 Z2398 45),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z180,Z4124,Z180,Z180⟩,⟨Z959,(R (R Z4962 u56 56) u120 120),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6740,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z328,(R (R Z4355 u56 56) u120 120),Z328,Z328⟩,⟨Z1111,(R Z5097 u112 112),Z1111,Z1111⟩,⟨Z1951,(R Z5718 u96 96),Z1951,Z1951⟩,⟨Z3319,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z488,(R (R Z4680 u56 56) u120 120),Z488,Z488⟩,⟨Z1218,(R Z5230 u112 112),Z1218,Z1218⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z3550,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z719 u80 80),Z4859,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5430 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),(R Z6426 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z218,(R (R Z4175 u56 56) u120 120),Z218,Z218⟩,⟨Z990,(R Z5001 u127 127),Z990,Z990⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R u126 Z2768 126),(R Z6800 u116 116),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z357,Z4422,Z357,Z357⟩,⟨Z1139,(R Z5127 u96 96),Z1139,Z1139⟩,⟨(R u39 Z1984 39),(R Z5760 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3359,(R (R (R Z7304 u16 16) u80 80) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z509,(R Z4740 u96 96),Z509,Z509⟩,⟨(R u93 Z1286 93),(R (R Z5267 u96 96) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6110 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3615,(R Z7567 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R (R Z6510 u92 92) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z269,(R (R Z4240 u56 56) u120 120),Z269,Z269⟩,⟨Z1006,(R (R Z5043 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1824,(R (R Z5634 u56 56) u120 120),Z1824,Z1824⟩,⟨(R (R Z2836 u103 103) u120 120),Z6889,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z385,(R (R Z4498 u56 56) u120 120),Z385,Z385⟩,⟨Z1167,(R (R Z5153 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u39 Z2039 39),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3452,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z541,(R Z4767 u127 127),Z541,Z541⟩,⟨Z1350,Z5318,Z1350,Z1350⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3680,(R (R Z7706 u92 92) u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z573,Z4800,Z573,Z573⟩,⟨(R Z1407 u92 92),(R Z5362 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2364 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z162,Z4068,Z162,Z162⟩,⟨Z924,Z4943,Z924,Z924⟩,⟨(R u93 Z1593 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),(R Z6654 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z4318,Z298,Z298⟩,⟨(R u93 Z1076 93),Z5081,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5687,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3018,(R (R Z7070 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4603 u112 112),Z455,Z455⟩,⟨Z1199,Z5198,Z1199,Z1199⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z3503,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4834 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1437 u60 60),(R Z5402 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6358 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z185,Z4132,Z185,Z185⟩,⟨Z969,(R (R Z4975 u56 56) u120 120),Z969,Z969⟩,⟨Z1712,(R Z5554 u112 112),Z1712,Z1712⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6780 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4382,Z334,Z334⟩,⟨Z1116,(R Z5104 u96 96),Z1116,Z1116⟩,⟨Z1960,(R (R Z5724 u96 96) u127 127),Z1960,Z1960⟩,⟨Z3325,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z496,(R (R (R Z4695 u56 56) u112 112) u120 120),Z496,Z496⟩,⟨Z1230,Z5237,Z1230,Z1230⟩,⟨(R Z2210 u44 44),Z6054,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3570,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z724,(R Z4875 u127 127),Z724,Z724⟩,⟨(R u93 Z1490 93),Z5437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z6442 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z994,(R (R Z5007 u96 96) u112 112),Z994,Z994⟩,⟨(R u39 Z1770 39),(R Z5599 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u126 Z2778 126),(R Z6818 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z365,Z4435,Z365,Z365⟩,⟨Z1144,(R Z5133 u112 112),Z1144,Z1144⟩,⟨(R u39 Z1993 39),(R (R (R Z5785 u56 56) u120 120) u127 127),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z3373,(R Z7340 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z513,(R Z4750 u127 127),Z513,Z513⟩,⟨Z1304,(R (R Z5281 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6126 u92 92),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3619,(R Z7583 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4008 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4915,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6535,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z4258,Z277,Z277⟩,⟨Z1010,(R (R (R Z5053 u56 56) u120 120) u127 127),Z1010,Z1010⟩,⟨Z1831,(R Z5642 u127 127),Z1831,Z1831⟩,⟨(R u49 Z2901 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z392,(R Z4527 u96 96),Z392,Z392⟩,⟨Z1175,(R (R Z5161 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2069,(R (R (R Z5859 u56 56) u120 120) u127 127),Z2069,Z2069⟩,⟨Z3458,(R (R (R Z7420 u16 16) u80 80) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z546,Z4771,Z546,Z546⟩,⟨(R (R Z1357 u92 92) u122 122),Z5330,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2321 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z4806,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R Z5368 u96 96) u112 112),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6319 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z166,(R Z4078 u96 96),Z166,Z166⟩,⟨Z929,(R Z4951 u127 127),Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z5525,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),Z6674,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4326 u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1091,(R Z5087 u127 127),Z1091,Z1091⟩,⟨Z1931,(R (R Z5694 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7078 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z466,(R Z4618 u127 127),Z466,Z466⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R Z2158 u44 44),Z5994,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3527,(R (R Z7449 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z692 u16 16),Z4842,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5411 u112 112) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6382,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z189,Z4144,Z189,Z189⟩,⟨Z979,(R (R Z4987 u56 56) u120 120),Z979,Z979⟩,⟨Z1735,(R (R Z5568 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2713 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4387,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1121,(R Z5110 u112 112),Z1121,Z1121⟩,⟨Z1967,(R (R Z5737 u96 96) u127 127),Z1967,Z1967⟩,⟨Z3333,(R (R Z7293 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z501,(R (R (R Z4718 u56 56) u120 120) u127 127),Z501,Z501⟩,⟨(R (R Z1251 u96 96) u120 120),Z5251,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u108 Z2219 108),Z6070,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3587,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z768,(R (R (R Z4894 u56 56) u112 112) u120 120),Z768,Z768⟩,⟨(R u93 Z1496 93),Z5445,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6462,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,(R Z4211 u96 96),Z255,Z255⟩,⟨Z998,(R (R Z5017 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1813 u103 103),Z5608,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u39 Z2801 39),(R Z6823 u116 116),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4451 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1148,(R Z5139 u96 96),Z1148,Z1148⟩,⟨(R u39 Z1999 39),(R Z5801 u127 127),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3395,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z519,Z4754,Z519,Z519⟩,⟨Z1316,(R (R Z5299 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R Z6146 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3639,(R (R Z7637 u92 92) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,Z4923,Z894,Z894⟩,⟨(R u29 Z1554 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z4266,Z285,Z285⟩,⟨Z1021,(R Z5062 u96 96),Z1021,Z1021⟩,⟨(R u108 Z1846 108),(R Z5654 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2916,(R (R Z6938 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4537 u56 56) u96 96) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1180,(R (R Z5174 u56 56) u120 120),Z1180,Z1180⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5883,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3464,(R (R Z7425 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z555,Z4775,Z555,Z555⟩,⟨Z1368,(R Z5335 u112 112),Z1368,Z1368⟩,⟨(R (R u109 Z2328 109) u125 125),Z6254,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u108 Z600 108),Z4814,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1416,Z5376,Z1416,Z1416⟩,⟨(R u45 Z2394 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z174,(R (R Z4106 u56 56) u120 120),Z174,Z174⟩,⟨Z933,Z4957,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6719,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z4334,Z317,Z317⟩,⟨Z1101,(R Z5091 u96 96),Z1101,Z1101⟩,⟨Z1943,(R (R (R Z5704 u56 56) u120 120) u127 127),Z1943,Z1943⟩,⟨(R Z3235 u64 64),Z7091,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4660 u56 56) u120 120),Z476,Z476⟩,⟨Z1209,(R (R Z5218 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u108 Z2173 108),Z6014,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3540,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z696,(R Z4850 u96 96),Z696,Z696⟩,⟨(R u29 Z1476 29),Z5422,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2495 49),Z6402,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z193,Z4156,Z193,Z193⟩,⟨Z985,Z4995,Z985,Z985⟩,⟨Z1755,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1755,Z1755⟩,⟨Z2744,(R (R (R Z6790 u16 16) u80 80) u122 122),Z2744,Z2744⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4406 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1131,Z5120,Z1131,Z1131⟩,⟨Z1974,(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),Z1974,Z1974⟩,⟨Z3351,(R (R Z7297 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z505,Z4735,Z505,Z505⟩,⟨(R u29 Z1255 29),(R Z5259 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2270 108),(R Z6090 u122 122),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3595,(R Z7490 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z774 u80 80),Z4906,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5453 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z4232,Z263,Z263⟩,⟨Z1002,(R Z5028 u127 127),Z1002,Z1002⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u39 Z2807 39),Z6848,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4470 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1158,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1158,Z1158⟩,⟨(R u39 Z2032 39),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3427,(R (R Z7407 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z528,Z4758,Z528,Z528⟩,⟨Z1327,Z5313,Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z6170,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3649,(R Z7646 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4033 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z905,(R Z4932 u112 112),Z905,Z905⟩,⟨(R u29 Z1564 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),(R Z6578 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z4278,Z289,Z289⟩,⟨(R Z1038 u116 116),(R (R Z5069 u56 56) u120 120),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1853 108),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6951,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4552 u96 96) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1184,(R Z5182 u127 127),Z1184,Z1184⟩,⟨(R u45 Z2089 45),Z5935,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3489,(R (R (R Z7431 u16 16) u80 80) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z560,Z4785,Z560,Z560⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z6278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z565,(R (R Z4795 u56 56) u120 120),Z565,Z565⟩,⟨Z1382,Z5356,Z1382,Z1382⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z152,Z4060,Z152,Z152⟩,⟨Z921,Z4940,Z921,Z921⟩,⟨(R u29 Z1569 29),(R (R (R Z5505 u56 56) u120 120) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z6610,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,Z4314,Z295,Z295⟩,⟨(R u29 Z1044 29),(R Z5077 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u116 116),(R Z5675 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3011,(R (R Z7053 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z441 65),Z4594,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z5194,Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z5962,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3498,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4825 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R (R Z5386 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2421 109),(R (R (R Z6343 u16 16) u80 80) u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,⟨Z960,(R Z4965 u127 127),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5541 u96 96) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6749 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z329,(R (R Z4356 u56 56) u120 120),Z329,Z329⟩,⟨Z1112,(R (R Z5098 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1953,(R Z5719 u96 96),Z1953,Z1953⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z491,(R Z4692 u127 127),Z491,Z491⟩,⟨(R Z1224 u56 56),(R (R Z5231 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2204,(R (R Z6042 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3551,(R (R Z7464 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z720 u80 80),(R (R Z4864 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5432 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2503 49),Z6430,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4176 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z991,(R Z5003 u96 96),Z991,Z991⟩,⟨Z1762,(R (R Z5594 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u126 Z2769 126),Z6806,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z359,Z4423,Z359,Z359⟩,⟨Z1140,Z5129,Z1140,Z1140⟩,⟨(R u39 Z1987 39),(R Z5773 u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3363,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3363,Z3363⟩⟩,⟨⟨Z510,Z4742,Z510,Z510⟩,⟨(R u93 Z1287 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6114,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3616,(R Z7572 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4911,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R Z6518 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,(R Z4252 u127 127),Z270,Z270⟩,⟨Z1007,(R Z5046 u127 127),Z1007,Z1007⟩,⟨Z1825,(R Z5637 u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6893,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z386,(R (R Z4500 u56 56) u120 120),Z386,Z386⟩,⟨Z1169,(R Z5156 u127 127),Z1169,Z1169⟩,⟨Z2041,(R (R Z5846 u112 112) u127 127),Z2041,Z2041⟩,⟨Z3454,(R (R Z7414 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z543,Z4768,Z543,Z543⟩,⟨(R Z1354 u92 92),Z5321,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2317 109),Z6202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3682,Z7733,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z4801,Z579,Z579⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5363 u96 96),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6314 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z163,Z4070,Z163,Z163⟩,⟨Z926,Z4946,Z926,Z926⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5520 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2586 49),(R Z6658 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z299,Z4320,Z299,Z299⟩,⟨(R u93 Z1077 93),Z5082,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z5688 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z7071 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4606 u56 56) u120 120),Z459,Z459⟩,⟨Z1200,Z5202,Z1200,Z1200⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨Z3505,(R (R Z7444 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4837 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1439 u60 60),(R Z5403 u112 112),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6362,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z186,Z4134,Z186,Z186⟩,⟨Z970,(R Z4978 u127 127),Z970,Z970⟩,⟨Z1723,(R (R Z5555 u56 56) u120 120),Z1723,Z1723⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6781 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4384,Z340,Z340⟩,⟨Z1117,Z5106,Z1117,Z1117⟩,⟨Z1962,(R Z5732 u96 96),Z1962,Z1962⟩,⟨Z3326,(R (R (R Z7199 u16 16) u80 80) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z497,(R (R (R Z4696 u56 56) u112 112) u120 120),Z497,Z497⟩,⟨Z1233,Z5241,Z1233,Z1233⟩,⟨(R Z2211 u44 44),(R Z6058 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3572,(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),(R (R Z4885 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R Z6450 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4196,Z244,Z244⟩,⟨Z995,(R (R (R Z5008 u56 56) u96 96) u120 120),Z995,Z995⟩,⟨Z1789,(R Z5602 u96 96),Z1789,Z1789⟩,⟨(R u126 Z2780 126),Z6819,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z366,Z4444,Z366,Z366⟩,⟨Z1145,(R (R Z5134 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u39 Z1994 39),Z5796,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z3375,(R Z7341 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z515,Z4751,Z515,Z515⟩,⟨Z1307,(R Z5284 u127 127),Z1307,Z1307⟩,⟨(R (R u108 Z2290 108) u112 112),Z6130,(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,⟨Z3620,(R Z7633 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4917 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5474,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2526 49),Z6538,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z4262,Z281,Z281⟩,⟨Z1011,Z5057,Z1011,Z1011⟩,⟨Z1834,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2902 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z395,(R Z4528 u96 96),Z395,Z395⟩,⟨Z1177,(R Z5164 u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R (R Z5865 u56 56) u112 112) u120 120) u127 127),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3460,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3460,Z3460⟩⟩,⟨⟨Z550,Z4772,Z550,Z550⟩,⟨(R Z1358 u122 122),Z5331,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R Z4809 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1412 u123 123),(R (R (R Z5369 u56 56) u96 96) u120 120),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2385 45),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z167,(R Z4080 u96 96),Z167,Z167⟩,⟨Z930,Z4953,Z930,Z930⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5527 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6694 u123 123),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4328 u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1936,(R Z5697 u127 127),Z1936,Z1936⟩,⟨(R u126 (R (R Z3209 u122 122) u125 125) 126),(R (R (R Z7079 u16 16) u80 80) u122 122),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨Z471,Z4652,Z471,Z471⟩,⟨Z1204,(R Z5211 u96 96),Z1204,Z1204⟩,⟨(R Z2159 u44 44),Z5998,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3528,(R (R (R Z7450 u16 16) u80 80) u122 122),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4845 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z5414 u56 56) u120 120) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,(R Z4146 u96 96),Z190,Z190⟩,⟨Z980,(R Z4990 u127 127),Z980,Z980⟩,⟨Z1736,(R Z5571 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4388,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1125,(R (R Z5111 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1969,(R (R Z5738 u96 96) u112 112),Z1969,Z1969⟩,⟨Z3335,(R (R Z7294 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z502,(R (R (R Z4719 u56 56) u120 120) u127 127),Z502,Z502⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5253 u112 112),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u108 Z2220 108),(R Z6078 u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3589,(R (R (R Z7483 u16 16) u80 80) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z771 u80 80),(R (R (R Z4900 u56 56) u120 120) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5447,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2512 113),(R Z6470 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z4218,Z256,Z256⟩,⟨Z999,Z5022,Z999,Z999⟩,⟨(R Z1814 u103 103),Z5610,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2802,(R (R Z6833 u92 92) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4454 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1152,(R Z5141 u96 96),Z1152,Z1152⟩,⟨(R u39 Z2001 39),(R Z5802 u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3399,(R (R Z7402 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z520,Z4755,Z520,Z520⟩,⟨Z1321,(R Z5302 u127 127),Z1321,Z1321⟩,⟨(R u45 Z2300 45),Z6150,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3641,(R (R Z7640 u92 92) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z898,Z4924,Z898,Z898⟩,⟨(R u29 Z1555 29),(R Z5480 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z6558 u122 122),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z4268,Z286,Z286⟩,⟨Z1027,Z5064,Z1027,Z1027⟩,⟨Z1848,(R Z5656 u96 96),Z1848,Z1848⟩,⟨(R (R (R Z2942 u122 122) u123 123) u125 125),(R (R Z6942 u16 16) u80 80),(R (R (R Z2942 u122 122) u123 123) u125 125),(R (R (R Z2942 u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z402,(R (R (R Z4538 u56 56) u96 96) u120 120),Z402,Z402⟩,⟨Z1181,(R Z5177 u127 127),Z1181,Z1181⟩,⟨(R (R Z2082 u112 112) u120 120),Z5899,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3465,(R (R Z7426 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z556,(R (R Z4780 u56 56) u120 120),Z556,Z556⟩,⟨Z1369,(R (R Z5336 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u108 Z606 108),Z4816,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1418,(R (R Z5378 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u45 Z2395 45),(R (R Z6335 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z177,(R (R Z4107 u56 56) u120 120),Z177,Z177⟩,⟨Z934,Z4959,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6723,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4336,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1106,Z5093,Z1106,Z1106⟩,⟨Z1945,(R Z5710 u96 96),Z1945,Z1945⟩,⟨Z3237,Z7110,Z3237,Z3237⟩⟩,⟨⟨Z478,(R Z4672 u127 127),Z478,Z478⟩,⟨Z1212,(R Z5221 u127 127),Z1212,Z1212⟩,⟨(R u108 Z2175 108),(R Z6022 u123 123),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3545,(R (R Z7457 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z714,(R Z4852 u96 96),Z714,Z714⟩,⟨(R u29 Z1477 29),Z5424,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4164,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,Z4996,Z986,Z986⟩,⟨Z1756,(R (R Z5580 u112 112) u127 127),Z1756,Z1756⟩,⟨Z2753,(R (R (R Z6791 u16 16) u80 80) u123 123),Z2753,Z2753⟩⟩,⟨⟨Z353,(R (R Z4407 u56 56) u120 120),Z353,Z353⟩,⟨Z1133,Z5121,Z1133,Z1133⟩,⟨Z1975,(R (R (R Z5746 u96 96) u112 112) u127 127),Z1975,Z1975⟩,⟨Z3352,(R (R Z7298 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z506,Z4736,Z506,Z506⟩,⟨(R u29 Z1261 29),(R Z5261 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6094 u123 123),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3596,(R Z7495 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z776,Z4907,Z776,Z776⟩,⟨(R u29 Z1503 29),(R Z5455 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R Z6486 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,(R Z4234 u112 112),Z265,Z265⟩,⟨Z1003,(R (R Z5038 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1819,(R (R Z5621 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2809 u56 56),(R Z6850 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z380,(R Z4471 u96 96),Z380,Z380⟩,⟨Z1160,(R (R Z5147 u96 96) u127 127),Z1160,Z1160⟩,⟨(R u39 Z2034 39),(R (R Z5810 u112 112) u127 127),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3434,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z531,Z4759,Z531,Z531⟩,⟨Z1328,Z5314,Z1328,Z1328⟩,⟨(R u45 Z2306 45),Z6178,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3672,(R Z7654 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4034 u56 56) u120 120),Z141,Z141⟩,⟨Z906,(R (R Z4933 u56 56) u120 120),Z906,Z906⟩,⟨(R u29 Z1565 29),(R Z5493 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z4280,Z290,Z290⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z5072 u127 127),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u108 Z1855 108),(R (R Z5662 u96 96) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6960 u92 92),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4555,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,(R (R (R Z5183 u56 56) u112 112) u120 120),Z1186,Z1186⟩,⟨Z2107,Z5939,Z2107,Z2107⟩,⟨Z3491,(R (R (R Z7432 u16 16) u80 80) u123 123),Z3491,Z3491⟩⟩,⟨⟨Z561,Z4787,Z561,Z561⟩,⟨Z1376,Z5345,Z1376,Z1376⟩,⟨(R u45 Z2334 45),(R Z6282 u122 122),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z567,(R Z4798 u127 127),Z567,Z567⟩,⟨Z1383,(R Z5358 u112 112),Z1383,Z1383⟩,⟨(R u109 Z2362 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z158,Z4064,Z158,Z158⟩,⟨Z922,(R Z4941 u96 96),Z922,Z922⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6614,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z296,Z4315,Z296,Z296⟩,⟨(R u29 Z1050 29),Z5078,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5676 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z3012,(R (R Z7068 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4595,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1197,Z5195,Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z5966,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3500,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4827 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1427,(R Z5398 u112 112),Z1427,Z1427⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6350,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z183,Z4128,Z183,Z183⟩,⟨Z967,Z4970,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u56 56),(R (R Z6764 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,Z4376,Z331,Z331⟩,⟨Z1113,(R Z5101 u127 127),Z1113,Z1113⟩,⟨Z1954,(R (R Z5720 u96 96) u112 112),Z1954,Z1954⟩,⟨Z3321,(R (R Z7193 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z492,(R (R (R Z4693 u56 56) u112 112) u120 120),Z492,Z492⟩,⟨(R Z1225 u56 56),(R Z5234 u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2205,Z6046,Z2205,Z2205⟩,⟨Z3559,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z721 u80 80),Z4869,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5433,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4186 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z992,(R Z5005 u96 96),Z992,Z992⟩,⟨Z1763,(R Z5597 u127 127),Z1763,Z1763⟩,⟨Z2770,(R Z6807 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z360,Z4424,Z360,Z360⟩,⟨Z1142,Z5131,Z1142,Z1142⟩,⟨(R u39 Z1989 39),(R (R Z5775 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z3366,(R Z7332 u92 92),Z3366,Z3366⟩⟩,⟨⟨Z511,Z4744,Z511,Z511⟩,⟨(R u93 Z1292 93),Z5278,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2283 108),Z6118,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3617,(R Z7578 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4912,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z6533,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z275,Z4254,Z275,Z275⟩,⟨Z1008,(R (R (R Z5047 u56 56) u112 112) u120 120),Z1008,Z1008⟩,⟨Z1828,(R Z5638 u112 112),Z1828,Z1828⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6902 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z389,(R Z4516 u96 96),Z389,Z389⟩,⟨Z1170,Z5158,Z1170,Z1170⟩,⟨Z2045,(R (R (R Z5849 u56 56) u120 120) u127 127),Z2045,Z2045⟩,⟨Z3455,(R (R Z7415 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z544,Z4769,Z544,Z544⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5323 u56 56) u120 120),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2318 109),(R Z6210 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3684,(R Z7742 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z4803,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1409 u92 92) u123 123),(R Z5364 u96 96),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨Z2382,(R (R Z6317 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z164,Z4072,Z164,Z164⟩,⟨Z927,(R Z4947 u112 112),Z927,Z927⟩,⟨(R Z1627 u16 16),(R Z5521 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2587 49),(R (R Z6662 u116 116) u122 122),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨(R u93 Z1082 93),(R Z5083 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z5689 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7073 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z460,(R (R Z4607 u56 56) u120 120),Z460,Z460⟩,⟨Z1201,(R (R Z5204 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2156,Z5982,Z2156,Z2156⟩,⟨Z3506,(R (R Z7445 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4838 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z4136,Z187,Z187⟩,⟨Z971,Z4981,Z971,Z971⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨(R u49 Z2682 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4385,Z343,Z343⟩,⟨Z1118,Z5108,Z1118,Z1118⟩,⟨Z1963,(R (R Z5733 u96 96) u112 112),Z1963,Z1963⟩,⟨Z3327,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z498,(R (R Z4706 u112 112) u127 127),Z498,Z498⟩,⟨Z1239,(R (R Z5243 u56 56) u120 120),Z1239,Z1239⟩,⟨(R Z2212 u44 44),Z6062,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3575,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),(R Z4888 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5442 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6454,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z996,(R (R Z5011 u96 96) u127 127),Z996,Z996⟩,⟨Z1811,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1811,Z1811⟩,⟨(R Z2783 u120 120),Z6820,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z369,Z4448,Z369,Z369⟩,⟨Z1146,(R Z5137 u127 127),Z1146,Z1146⟩,⟨(R u39 Z1995 39),(R Z5797 u112 112),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z3378,(R (R Z7398 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z517,Z4752,Z517,Z517⟩,⟨Z1309,(R (R Z5294 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3633,(R Z7634 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4920 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5475,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2527 49),(R Z6546 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z4264,Z282,Z282⟩,⟨Z1016,Z5058,Z1016,Z1016⟩,⟨Z1837,(R (R (R Z5649 u56 56) u120 120) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2907 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z398,(R (R Z4534 u96 96) u112 112),Z398,Z398⟩,⟨Z1178,Z5172,Z1178,Z1178⟩,⟨(R (R Z2079 u103 103) u120 120),Z5875,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3462,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z551,(R Z4773 u96 96),Z551,Z551⟩,⟨(R (R Z1359 u92 92) u122 122),Z5333,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2324 109),Z6242,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z593,(R Z4812 u127 127),Z593,Z593⟩,⟨Z1414,(R (R Z5372 u96 96) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2386 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z172,Z4087,Z172,Z172⟩,⟨Z931,Z4954,Z931,Z931⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5528 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6713,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z4330,Z314,Z314⟩,⟨Z1096,Z5089,Z1096,Z1096⟩,⟨Z1937,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1937,Z1937⟩,⟨(R Z3232 u64 64),(R (R (R Z7080 u16 16) u80 80) u123 123),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z472,(R (R Z4658 u56 56) u120 120),Z472,Z472⟩,⟨Z1206,Z5213,Z1206,Z1206⟩,⟨(R u108 Z2164 108),(R Z6006 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3531,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),(R Z4848 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2492 49),(R Z6390 u122 122),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z191,(R Z4148 u96 96),Z191,Z191⟩,⟨Z983,(R Z4991 u96 96),Z983,Z983⟩,⟨Z1737,(R Z5572 u112 112),Z1737,Z1737⟩,⟨(R Z2731 u125 125),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z4396,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1127,(R Z5114 u127 127),Z1127,Z1127⟩,⟨Z1970,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1970,Z1970⟩,⟨Z3337,(R (R Z7295 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z503,(R (R (R Z4720 u56 56) u120 120) u127 127),Z503,Z503⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5254 u56 56) u120 120),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u108 Z2224 108),Z6082,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3591,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z772 u80 80),Z4904,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R Z5449 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z6474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z4220,Z261,Z261⟩,⟨Z1000,Z5023,Z1000,Z1000⟩,⟨Z1815,(R Z5616 u127 127),Z1815,Z1815⟩,⟨(R u39 Z2804 39),Z6840,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4455 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(R Z5142 u96 96),Z1154,Z1154⟩,⟨Z2030,(R (R Z5803 u56 56) u120 120),Z2030,Z2030⟩,⟨Z3413,(R (R Z7403 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z522,Z4756,Z522,Z522⟩,⟨Z1322,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2301 45),Z6154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3642,(R (R Z7641 u92 92) u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z900,(R Z4926 u96 96),Z900,Z900⟩,⟨(R u29 Z1556 29),Z5488,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z6562 u123 123),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z287,(R Z4270 u96 96),Z287,Z287⟩,⟨(R Z1036 u92 92),Z5066,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u108 Z1849 108),(R Z5657 u96 96),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2956,(R (R (R Z6943 u16 16) u80 80) u122 122),Z2956,Z2956⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4539 u56 56) u96 96) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1182,(R Z5178 u112 112),Z1182,Z1182⟩,⟨Z2083,Z5907,Z2083,Z2083⟩,⟨Z3467,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z557,(R Z4783 u127 127),Z557,Z557⟩,⟨Z1370,(R Z5339 u127 127),Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z6262,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4817,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1419,(R Z5381 u127 127),Z1419,Z1419⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6338 u16 16) u80 80) u122 122),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z178,(R (R Z4108 u56 56) u120 120),Z178,Z178⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z6733 u16 16) u80 80),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨(R u39 Z320 39),Z4344,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1107,Z5095,Z1107,Z1107⟩,⟨Z1946,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1946,Z1946⟩,⟨Z3317,(R Z7124 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z483,(R (R Z4677 u56 56) u120 120),Z483,Z483⟩,⟨Z1213,(R Z5224 u96 96),Z1213,Z1213⟩,⟨(R u108 Z2177 108),Z6030,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3546,(R (R (R Z7458 u16 16) u80 80) u122 122),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z715,(R (R (R Z4855 u56 56) u96 96) u120 120),Z715,Z715⟩,⟨(R u29 Z1483 29),Z5425,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2497 49),Z6414,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4171 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z988,(R Z4997 u112 112),Z988,Z988⟩,⟨Z1759,(R (R (R Z5583 u56 56) u120 120) u127 127),Z1759,Z1759⟩,⟨(R (R Z2755 u56 56) u62 62),Z6793,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z354,(R (R Z4408 u56 56) u120 120),Z354,Z354⟩,⟨Z1134,(R (R Z5123 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u39 Z1978 39),(R (R (R (R Z5749 u56 56) u96 96) u120 120) u127 127),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3353,(R (R Z7299 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z507,Z4738,Z507,Z507⟩,⟨Z1278,(R (R Z5263 u96 96) u112 112),Z1278,Z1278⟩,⟨(R u108 Z2272 108),Z6102,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3613,(R Z7501 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3976,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z830,Z4908,Z830,Z830⟩,⟨(R u29 Z1505 29),(R Z5457 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R Z6494 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,(R (R Z4238 u56 56) u120 120),Z267,Z267⟩,⟨Z1004,(R Z5041 u127 127),Z1004,Z1004⟩,⟨Z1821,(R Z5624 u127 127),Z1821,Z1821⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6857 u116 116),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z382,Z4479,Z382,Z382⟩,⟨Z1164,Z5148,Z1164,Z1164⟩,⟨(R u39 Z2035 39),(R (R (R Z5813 u56 56) u120 120) u127 127),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3437,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3437,Z3437⟩⟩,⟨⟨Z536,Z4761,Z536,Z536⟩,⟨Z1333,(R Z5316 u96 96),Z1333,Z1333⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3674,(R Z7661 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4035 u56 56) u120 120),Z146,Z146⟩,⟨Z907,(R Z4936 u127 127),Z907,Z907⟩,⟨(R u29 Z1566 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),Z6586,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,(R (R Z4298 u56 56) u120 120),Z291,Z291⟩,⟨(R (R Z1040 u92 92) u116 116),Z5073,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1857,(R (R Z5668 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2970 u60 60),Z6974,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4556,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R (R Z5186 u112 112) u127 127),Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R Z5947 u123 123),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3493,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z562,Z4789,Z562,Z562⟩,⟨Z1377,(R (R Z5348 u56 56) u120 120),Z1377,Z1377⟩,⟨(R u45 Z2336 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31962 ok31962)
