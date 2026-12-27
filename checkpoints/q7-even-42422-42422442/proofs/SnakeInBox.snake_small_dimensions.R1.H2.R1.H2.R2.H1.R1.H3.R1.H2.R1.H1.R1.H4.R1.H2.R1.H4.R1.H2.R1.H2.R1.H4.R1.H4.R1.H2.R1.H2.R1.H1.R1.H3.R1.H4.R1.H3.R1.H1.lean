import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s40875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067233) (lf 8560118002699601379364) (lf 57349)) (node (lf 12282355879) (lf 116561118134336) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231151792) (lf 138554572243056) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3375405) (lf 9445615772429915291704) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 9371864807339775852568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 1044920335097200652) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 9445408580458776805384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840616371656237074) (lf 3514795) (lf 9445804952201567518828) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 1153059503249293332) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107241) (lf 6493992582353198022670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893333) (lf 98966515908636) (lf 10268893333) (lf 10268893333)) (node (lf 1548443) (lf 8855337974269622157364) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130538757541249062) (lf 6510321693) (lf 6510321693)) (node (lf 2023669) (lf 6789140491931134230550) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 12416508041) (lf 1966192) (lf 12416508041) (lf 12416508041)) (node (lf 954875284611965060) (lf 1130484879457419272) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986864231) (lf 1130538760359821392) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932939) (lf 3178809) (lf 8560181070686570725444) (lf 42333143932939)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 738675560569667598) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 7674728314962298044424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6641530511650192507012) (lf 3342703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 9298239963929923944478) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1062934734277804054) (lf 16577650887) (lf 16577650887)) (node (lf 9445818464107210014928) (lf 6051207677487115059220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1946329101) (lf 109961766567966) (lf 1946329101) (lf 1946329101)) (node (lf 8389140541) (lf 9371846809433940754486) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1098975076504469552) (lf 16980353181) (lf 16980353181)) (node (lf 2105529) (lf 7305739397988488773654) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 9076689888258703278118) (lf 13221798021)) (node (lf 1044936279761125512) (lf 7084261376612771282968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 1130517864806744072) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 9076861041537218084932) (lf 7527046286980775231620)) (node (lf 1369155863667154990) (lf 7822284264148849655836) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1712209) (lf 1130534357884059662) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 9002947931467330224136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 3375485) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 7527172396562072010796) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843413) (lf 891802896575283236) (lf 1843413) (lf 1843413)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459918) (lf 131952938975276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 1071957876786708536) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 8560226081394077073430) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 8707800048277673082928) (lf 13355786375)) (node (lf 59926403915789) (lf 7379517368183718068248) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 1130484879725854732) (lf 14027399367) (lf 14027399367)) (node (lf 16175145161) (lf 7305577260705321746440) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 3342673) (lf 9445840960107865620550) (lf 1204243)) (node (lf 12148170899) (lf 8855211861385427648542) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 891797948303196180) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202601) (lf 7674512144379207122956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9371765740242601426990) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 8781541973183208931348) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1315106069726666756) (lf 1474612) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114325175) (lf 9372081002112122585152) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 7674593222366639472676) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1161938600137375748) (lf 17249050865) (lf 7674728330355460833316) (lf 1161938600137375748)) (node (lf 15503646887) (lf 139650862661696) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 9298240000213807661152) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490135177) (lf 3506479) (lf 8781541992974418231352) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 9371909843336049639448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656552321162) (lf 1071941932861472780) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623227781164) (lf 7305658325498614562824) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516071190675) (lf 3342691) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 7822338308443889827870) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 1130494776001740822) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 7674584203072756809742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393365) (lf 112160655638556) (lf 12416393365) (lf 12416393365)) (node (lf 1564827) (lf 116560312827956) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 882802294390292528) (lf 8389369933) (lf 8389369933)) (node (lf 17249001657) (lf 8560027923010472411158) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 9445669804630327558180) (lf 2483200005)) (node (lf 11879620745) (lf 138552693194836) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 1130493675550572552) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3359035) (lf 9076689904751377694788) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 95667980976156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 828747553117241358) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 9076680864566774104072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7084360466799689891884) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130537656955863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818463007429755056) (lf 7674521155976508391444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 846763051944411276) (lf 123155906297886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107757) (lf 9371864823832450269238) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1153018272033013808) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 9445561710542689075222) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 8707908129171172032550) (lf 1543577607)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 1130533257969762312) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551800420) (lf 1153059509154873452) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9961448981879698046982) (lf 3260743) (lf 8560226107782356140102) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 7527172387765978988572) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 1153059502846640142) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 8781695088973470040072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 9298077842039919706156) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1745049) (lf 1044925283906158628) (lf 1745049) (lf 1745049)) (node (lf 16980549875) (lf 8560117993903508357140) (lf 16980549875) (lf 16980549875))) (node (node (lf 6509813789) (lf 100067235512366) (lf 6509813789) (lf 6509813789)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1130538758749208632) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 9445669796933746163734) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 9076843016143592292400) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 105563317338136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512009) (lf 1130493675819008012) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3473749) (lf 9445777915210640457808) (lf 12013707411)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1044920335634071572) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202545) (lf 7305649320498383061004) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1677910037) (lf 109961363914776) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 7822239241346715402292) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 8707800032884510294036) (lf 17114783987) (lf 17114783987))) (node (node (lf 15369347237) (lf 139650057355316) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 133056612319460) (lf 1130537660042870852) (lf 133056612319460) (lf 133056612319460)) (node (lf 70927023841345) (lf 7231916400593078714404) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 7674737337554715590692) (lf 1138823)) (node (lf 1035927981531652230) (lf 1671244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953868503918762827780) (lf 96767426125872) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3309873) (lf 9002947957855609290808) (lf 9597722763)) (node (lf 61026184060943) (lf 7526983236581629083676) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1107970729880502284) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 7305739390291907379208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86321931657349) (lf 3260777) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 9371864810638310735902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 882790749182656534) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507191877809) (lf 9076536752677232869390) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 237595) (lf 131951865233436) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 9372026952319524274228) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 936845489918836784) (lf 15101305037) (lf 15101305037)) (node (lf 17248985321) (lf 7231871356900223533078) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 9076843009546522525732) (lf 10000343173)) (node (lf 15637717129) (lf 139654889193596) (lf 15637717129) (lf 15637717129)) (node (lf 1468229558448218118) (lf 1130500272620437512) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257863) (lf 1108013062084804712) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3350935) (lf 9002947964452679057476) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 8855247889082935050268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 891797947900542990) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 8707754990291166740488) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 3211639) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761493) (lf 747687708499165220) (lf 1761493) (lf 1761493)) (node (lf 16443662547) (lf 9076473705580984451092) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414155484147122316) (lf 95669054717996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 891813891691561016) (lf 15101321431) (lf 15101321431)) (node (lf 2056427) (lf 8707745990788493377558) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 7305739412282139934768) (lf 2617368583)) (node (lf 15772016811) (lf 6715425574329711493144) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130537656016338952) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551784008) (lf 1153059509289091182) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96217938911371) (lf 3408201) (lf 9076734941847163109446) (lf 96217938911371)) (node (lf 12953460909) (lf 131951865233436) (lf 12953460909) (lf 12953460909)) (node (lf 1513271053890756680) (lf 1130493676355878932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144046262788374702) (lf 8781713103371979554824) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 9298239971626505338924) (lf 12416639157) (lf 12416639157)) (node (lf 1646745) (lf 1071946881670430756) (lf 1646745) (lf 1646745)) (node (lf 16980549845) (lf 9445561709443177447444) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362313753) (lf 1425454) (lf 4362313753) (lf 4362313753)) (node (lf 8523341871) (lf 8855401031261475225664) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 1153059505665212472) (lf 876645) (lf 876645)) (node (lf 115457138711704186097745982) (lf 9445777883324803252246) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9445795912016963928112) (lf 1122313)) (node (lf 103915728511141) (lf 8855301930079440338968) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 1130500272888872972) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 6789077433839769534472) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 9445831958406169002064) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 1071941933398343700) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 9076680866765797359628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825410071) (lf 117657945423896) (lf 3825410071) (lf 3825410071)) (node (lf 1581241) (lf 9371765743541136310324) (lf 1581241) (lf 1581241)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 17114783959) (lf 8707908119275567382548) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413499013) (lf 1490998) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575993) (lf 9371900864724097204300) (lf 8657575993) (lf 8657575993)) (node (lf 7047258181) (lf 1153059506470518852) (lf 7047258181) (lf 7047258181)) (node (lf 70926889525345) (lf 8707655926492527198244) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 9002902910864219226148) (lf 1089541)) (node (lf 15637733541) (lf 139651667968076) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 1130480481410842632) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1130534362313244752) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3359031) (lf 9076843020541638803512) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8855148809891132719132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 698139315632504846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 8781478916191355863048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 3244397) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 936833944711200790) (lf 14430134471) (lf 14430134471)) (node (lf 141303419347121) (lf 8707800029585975410702) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 9298023804341949300790) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1062946279485440048) (lf 16980353237) (lf 16980353237)) (node (lf 16443580601) (lf 7305703369191469744150) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 9076590809066900946982) (lf 11074117765)) (node (lf 15637880969) (lf 7526974227183351070744) (lf 15637880969) (lf 15637880969)) (node (lf 117661167575174) (lf 1130511267736879112) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3178821) (lf 9076843027138708570180) (lf 774704907278172292)) (node (lf 62126769446959) (lf 7896026204447548293148) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707800064226900869260) (lf 1044920335231418382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541573166) (lf 9445624753240890982408) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 47832446984211) (lf 3342711) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 7896026213243641315372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761481) (lf 828752501791981604) (lf 1761481) (lf 1761481)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122606218043535) (lf 109962706092076) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 9372026953419035902006) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1044936279022436408) (lf 14967038111) (lf 14967038111)) (node (lf 114852675792889672658288700) (lf 8560181045397803286550) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 8560181059691454447664) (lf 4765048839)) (node (lf 26941055082509) (lf 7896017195049270280216) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1153059502443986952) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 9076428662987640897544) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667109314694) (lf 3490125) (lf 9076843028238220197958) (lf 95667109314694)) (node (lf 1080969475564880044) (lf 9298113862040845713436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159329734856) (lf 1130500273425743892) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 9445804897225986129928) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 100067235512366) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1130538757407031332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 9076680871163843870740) (lf 2023543) (lf 2023543))) (node (node (lf 1297071879068287000) (lf 139649654702126) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 1130517868833275972) (lf 942187) (lf 942187)) (node (lf 9445881521099734106334) (lf 6494001601647080685604) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205143286557491204) (lf 3227943) (lf 8560172056890246201400) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 8855337958876459368472) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 891797947766325260) (lf 15638077641) (lf 15638077641)) (node (lf 68726792478765) (lf 8559964864919107715080) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 29139004497941) (lf 3318163) (lf 9445804950002544263272) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 9371765731446508404766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416787) (lf 1107970730417373204) (lf 16443416787) (lf 16443416787)) (node (lf 70926084153393) (lf 9076861010750892507148) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31337759285257) (lf 139648178307096) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 9371810779537410097204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130534359494672422) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 9445804903823055896596) (lf 16577650871) (lf 16577650871))) (node (node (lf 1324087980348203014) (lf 139650191573046) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 141300197695665) (lf 131955623329876) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605)) (node (lf 17249067261) (lf 9445525689442251440164) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 90117) (lf 17249067201) (lf 8707691955289546227748) (lf 90117)) (node (lf 11745419399) (lf 123158187999296) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231119024) (lf 9298239994716249522262) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3391789) (lf 7674737348549831868472) (lf 13490004103)) (node (lf 8707655931444491223180) (lf 131951596797976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996939) (lf 1130531059214909452) (lf 5167996939) (lf 5167996939)) (node (lf 110016824881924623630630988) (lf 7674584199774221926408) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 9076897092324469669996) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8855301933377975222302) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 738675561106538518) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363565) (lf 6789140487533087719438) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 100066027552796) (lf 10268893321) (lf 10268893321)) (node (lf 2056381) (lf 7822338320538517733428) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1153059504457252902) (lf 6241820749) (lf 6241820749)) (node (lf 16577896633) (lf 7231862349700968775702) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 8781587017975575740452) (lf 1409392645)) (node (lf 15637880999) (lf 2064508) (lf 15637880999) (lf 15637880999)) (node (lf 1026932878649892996) (lf 698140414741495816) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927751) (lf 1153059507275825232) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3211577) (lf 8707755023276515573828) (lf 42334217805837)) (node (lf 131404458746023) (lf 94568469331996) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 747682759824424974) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 8560172030501967134728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 3375473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 9372026940224896368670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1130533258909286422) (lf 14430036119) (lf 14430036119)) (node (lf 9445818464107210014896) (lf 6789077440436839301140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85837127663780156267462668) (lf 112160789856286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130537658700693552) (lf 1826911) (lf 1826911)) (node (lf 1908921) (lf 7674674279463350894614) (lf 1908921) (lf 1908921)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 8707800042780114944038) (lf 7231862348606289805445)) (node (lf 1044936280432230536) (lf 7526983234382605828120) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453701) (lf 1044920334828765192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1108015258960576620) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3162439) (lf 9445795923012080205892) (lf 918828892453707908)) (node (lf 1369155863667154988) (lf 7896071240443822080028) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53331750395977) (lf 1098963530759962638) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 9076734907762302648328) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279848181766) (lf 3391869) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239449) (lf 1130512369127571492) (lf 15101239449) (lf 15101239449)) (node (lf 13724936101522781798484) (lf 7231952420594004721684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 9298077853035035983936) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976450695248) (lf 1130534360702631992) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131196) (lf 8707800033984021921814) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 9076734929752535203888) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 8855256894083166552088) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 698140415009931276) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908937) (lf 7674512142180183867400) (lf 1908937) (lf 1908937))) (node (node (lf 1543675923) (lf 3375445) (lf 8707908152260916215888) (lf 1543675923)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 6125057699778824273932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 9371846805035894243374) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386258998) (lf 9076689878363098628116) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1315106070263537668) (lf 116560312827956) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 8560036937906308562980) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 8560172045895129923620) (lf 1106053)) (node (lf 15503515783) (lf 112163608428616) (lf 15503515783) (lf 15503515783)) (node (lf 55531042086981) (lf 9372026976508780085344) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1153030366660919366) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803497552822404) (lf 3178801) (lf 9076689898154307928120) (lf 900803497552822404)) (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130534357749841932) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235091) (lf 3178857) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 792718756635082774) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 8560027918612425900046) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393353) (lf 1277980) (lf 12416393353) (lf 12416393353)) (node (lf 2056383) (lf 131953475846196) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1130511270421233712) (lf 6241755165) (lf 6241755165)) (node (lf 2023657) (lf 9002749780780306956310) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 15637815461) (lf 139652204838996) (lf 15637815461) (lf 15637815461)) (node (lf 47833655336967) (lf 747682759421771784) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121271134789636) (lf 3391803) (lf 9445624786226239815748) (lf 9887797121271134789636)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1130504671069667342) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 9445615746041636225032) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957885309060) (lf 3277173) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 7379508371979579588652) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1107970730551590934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 8559964871516177481748) (lf 1990771) (lf 1990771))) (node (node (lf 990878240020267148) (lf 131951999451166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107741) (lf 116560447045686) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 1153059505128341552) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 7305793441184017317910) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 9076843010646034153510) (lf 2617319431)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 1071941932593037320) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 1130537662861443182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215988393071165446) (lf 3293511) (lf 8707800060372300988486) (lf 1215988393071165446)) (node (lf 12953460911) (lf 8855355975473992138780) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060552) (lf 698140415546802196) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144046262788374758) (lf 9003056017858387312648) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937331224) (lf 116559775957036) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843401) (lf 1130531060825522212) (lf 1843401) (lf 1843401)) (node (lf 16443662517) (lf 8707691946493453205524) (lf 16443662517) (lf 16443662517))) (node (node (lf 4362330137) (lf 105564793733166) (lf 4362330137) (lf 4362330137)) (node (lf 4228309023) (lf 131954281152576) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 1153022668266995739) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 8707908120375079010326) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 9445777897618454413360) (lf 13355901063)) (node (lf 97318390292645) (lf 7822284261949826400280) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 747682759690207244) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 9076464691784659927048) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 3539285) (lf 9076861048134287851600) (lf 14161191059)) (node (lf 1089971177462849682) (lf 98966650126366) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1089988771796639890) (lf 1130531059751780372) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856716849) (lf 7674584201973245181964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13745439023113) (lf 112160387203096) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515701) (lf 7896026217641687826484) (lf 1515701) (lf 1515701)) (node (lf 1826971) (lf 936839992360697894) (lf 1826971) (lf 1826971)) (node (lf 16577880279) (lf 9002947938064399990804) (lf 16577880279) (lf 16577880279))) (node (node (lf 12148056197) (lf 105565330604086) (lf 12148056197) (lf 12148056197)) (node (lf 8657575999) (lf 138552156323916) (lf 8657575999) (lf 8657575999)) (node (lf 1876069) (lf 1107993270875504708) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 7305703376888051138596) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 8560181053094384680996) (lf 1204359)) (node (lf 11879637157) (lf 116561923440716) (lf 11879637157) (lf 11879637157)) (node (lf 11953940561512800755716) (lf 129752774959212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 1062963871671484496) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3391797) (lf 9076734934150581715000) (lf 11476770955)) (node (lf 25841409253391) (lf 86871887822876) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 7674674271766769500168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 3309929) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 8707745986390446866446) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253979) (lf 138548935098396) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 7379562420672666271798) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130517867491098672) (lf 16980386013) (lf 16980386013)) (node (lf 2105589) (lf 7305658333195195957270) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 9445777891021384646692) (lf 11074084997)) (node (lf 12416589961) (lf 5829873772398985314328) (lf 12416589961) (lf 12416589961)) (node (lf 12027736550504451858438) (lf 828747552714588168) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3408193) (lf 9076734940747651481668) (lf 112710479093893)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574823) (lf 8781541966586139164680) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8855247897879028072492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150809) (lf 1130494776941264932) (lf 14430150809) (lf 14430150809)) (node (lf 16443662515) (lf 9445408587055846572052) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 8855401025763917086774) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1130512370469748792) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 9076680872263355498518) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 7674674293757002055728) (lf 4764852231)) (node (lf 1053937981860438154) (lf 7084360455804573614104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259970569) (lf 1107970729612066824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1130538762775740532) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911367) (lf 3457353) (lf 9445669823322025230406) (lf 96217938911367)) (node (lf 16174686381) (lf 138548935098396) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 747682760227078164) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341934) (lf 9003074032256896827400) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 7084369475098456277038) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008923978503880856) (lf 1098968479434702884) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549813) (lf 7305793440084505690132) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509797401) (lf 116559910174766) (lf 6509797401) (lf 6509797401)) (node (lf 8523341855) (lf 9298122889031309770816) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 891820488761327684) (lf 942181) (lf 942181)) (node (lf 115457101795695841518534718) (lf 9076861016248450646038) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1188963496369373188) (lf 3326245) (lf 9445804919216218685488) (lf 1188963496369373188)) (node (lf 97318390243469) (lf 9298023787849274884120) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 828747552983023628) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 7231799291609604079624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3490135) (lf 8781713156148537688168) (lf 1220629)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 1130534358286712852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084186161) (lf 9076689873965052117004) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31337759301641) (lf 123155503644696) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 7822284277342989189172) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1062940781927301158) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 8781695095570539806740) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026919682631049348) (lf 116560447045686) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8657575985) (lf 9371909871923351961676) (lf 8657575985) (lf 8657575985)) (node (lf 7047258149) (lf 936857584546742342) (lf 7047258149) (lf 7047258149)) (node (lf 70926889525313) (lf 8781442902787499622436) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 872488965) (lf 3162371) (lf 9076689887159191650340) (lf 872488965)) (node (lf 12416589991) (lf 1736788) (lf 12416589991) (lf 12416589991)) (node (lf 112713432342661) (lf 698136016694919176) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 1098992668690514000) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 9445777902016500924472) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 9297870667660967264284) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1130484879860072462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 9002839845076273135624) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 3309933) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 139648580960286) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 1130517865746268182) (lf 14430134423) (lf 14430134423)) (node (lf 132507057660081) (lf 9076734911060837531662) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1130533260654116912) (lf 14832803997) (lf 14832803997)) (node (lf 2007225) (lf 7674638250666331865110) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 9076680881059448520742) (lf 13221601413)) (node (lf 828759099600830600) (lf 85772107743256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126457260597382) (lf 891797947497889800) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 1099008061853302892) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3195205) (lf 9445777908613570691140) (lf 918820095354028164)) (node (lf 62126769446957) (lf 7379562406379015110684) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541540398) (lf 8560226073697495678984) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430052505) (lf 1130504672546062372) (lf 14430052505) (lf 14430052505)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295)) (node (lf 114852675792889672121417788) (lf 8781541974282720559126) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597689991) (lf 3293463) (lf 8781541988576371720240) (lf 9597689991)) (node (lf 59926672416805) (lf 8855247886883911794712) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 698136016963354636) (lf 13490512069) (lf 13490512069)) (node (lf 1908965) (lf 5534689829625983565832) (lf 1908965) (lf 1908965))) (node (node (lf 95668115988618) (lf 3178833) (lf 9445777909713082318918) (lf 95668115988618)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 1130504671472320532) (lf 131955422757064) (lf 131955422757064)) (node (lf 70926084202605) (lf 9076897037348888281096) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6715326495144419672198) (lf 85772107743256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 7896026214343152943150) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1153059504323035172) (lf 1827037) (lf 1827037)) (node (lf 65428660084791) (lf 7674737328758622568468) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1297089471254331416) (lf 100067638165556) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 1594336947366314084) (lf 1044942876092203076) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445881521099734106302) (lf 6789149506826970382372) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188989885655097350) (lf 3260711) (lf 8707746009480191049784) (lf 1188989885655097350)) (node (lf 103915460010125) (lf 112160387203096) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 1130512367516958732) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 8707538817509052563464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 3375457) (lf 9076897090125446414440) (lf 46731190542357)) (node (lf 101716973740181) (lf 7527136360068471586846) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 1130538756333289492) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 6051198666989325418510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410057) (lf 86871887822876) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1098969578946330662) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 9445840932620074926100) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1324114369164197927) (lf 109964048269376) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 869299194305118384) (lf 138552693194836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1062958374113345606) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002353) (lf 7231952429390097743908) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 155653) (lf 141304358904001) (lf 9076626836764408348708) (lf 155653)) (node (lf 15503581351) (lf 131954281152576) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620096901296) (lf 9372026971011221946454) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3457325) (lf 8560181064089500958776) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 138548666662936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1062934733606715404) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 8707601867903835865096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840616371656237060) (lf 3195235) (lf 9445840980998586548332) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 1130493676490096662) (lf 14295802005) (lf 14295802005)) (node (lf 132507192107217) (lf 7231862345302922264590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393367) (lf 105563585773596) (lf 12416393367) (lf 12416393367)) (node (lf 1564851) (lf 8855355988668131672116) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 828759098861748272) (lf 8389369941) (lf 8389369941)) (node (lf 17249001705) (lf 7305649325995941199894) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 9002947946860493013028) (lf 2483134469)) (node (lf 15637733513) (lf 2080894) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276696404100) (lf 1130485978969063432) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652997285959254020) (lf 3277113) (lf 8781541999571487998020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 8855211860285916020764) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1130494775464869902) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 8707745983091911983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309074) (lf 3408241) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 9372080983420424912926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 1071941933532561430) (lf 16577650839) (lf 16577650839)) (node (lf 8892402629997261095088) (lf 7231799298206673846292) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103914386137229) (lf 1294366) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 7896125297933001785398) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1107982275759226928) (lf 6510338135) (lf 6510338135)) (node (lf 1153056760913526968) (lf 8560117995003019984918) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1105927) (lf 3260685) (lf 9076734924254977064998) (lf 1105927)) (node (lf 1044936280432214152) (lf 86871619387416) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 1130538762238869612) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3211591) (lf 9445804930211334963268) (lf 1171471)) (node (lf 11879702701) (lf 8265006121918684200988) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 1107970730014720014) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 9445669789237164769288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745097) (lf 936838892849070116) (lf 1745097) (lf 1745097)) (node (lf 13724936101522781798452) (lf 7305739396888977145876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080612377) (lf 139649520484396) (lf 2080612377) (lf 2080612377)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 1098979474550980664) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345000124) (lf 9002947939163911618582) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7379562404179991855128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 1130485979237498892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 8781695128555888640080) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 936833944576983060) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 6493992581253686394892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 117659421818926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 13798700558169410289718) (lf 9445624759837960749076) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12148121765) (lf 131953475846196) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 131954818023496) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1130534361507938372) (lf 1990887) (lf 1990887)) (node (lf 70927023841393) (lf 9445480653445977653284) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 9002893903664964468772) (lf 1138821)) (node (lf 100617059360903) (lf 1638472) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 9372081019704308629600) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1153059506604736582) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3211569) (lf 9445624779629170049080) (lf 1138699)) (node (lf 26941189316623) (lf 6715326497336932417564) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1098963530625744908) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 8781397851398063046664) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 3211625) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 8855355976573503766558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1130500273559961622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 8781388847497343172622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 9298113875234985246772) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 891809493645049904) (lf 8389369885) (lf 8389369885)) (node (lf 16577798329) (lf 9076536757075279380502) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 12416491657) (lf 138554572243056) (lf 12416491657) (lf 12416491657)) (node (lf 1468229559387750471) (lf 1130494775062216712) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040927463) (lf 1099005862830047336) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3473723) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 7527082315773431414812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 7674737322161552801800) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7527082324569524437036) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255893) (lf 1130538756467507222) (lf 15101255893) (lf 15101255893)) (node (lf 7986913395) (lf 8707538824106122330132) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873428) (lf 138549069316126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 131953610063926) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 882806692436803640) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 7674728322658879438870) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3260687) (lf 9076861025044543668262) (lf 4764803079)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1130534357481406472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 1108016360619688046) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1215997189164187654) (lf 3342663) (lf 8781587036667273412678) (lf 1215997189164187654)) (node (lf 16174686383) (lf 9298077833243826683932) (lf 16174686383) (lf 16174686383)) (node (lf 1513271052884082760) (lf 1130485979774369812) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 9076842994153359736840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834823) (lf 3359103) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 131952938975276) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101141145) (lf 1062939682415673380) (lf 15101141145) (lf 15101141145)) (node (lf 139104664576213) (lf 8781478922788425629716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509813785) (lf 109962840309806) (lf 6509813785) (lf 6509813785)) (node (lf 8523341879) (lf 138551351017536) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 1153022670079524920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023792239) (lf 8781695096670051434518) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 97318390292621) (lf 7896071238244798824472) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1130494775330652172) (lf 14027399365) (lf 14027399365)) (node (lf 15906726059) (lf 9445399573259522048008) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3359063) (lf 9445795929609149972560) (lf 12013723795)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1062934734143586324) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 8560027917512914272268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31337759301653) (lf 1245208) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 8855256909476329340980) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1130517866820010022) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 9076734914359372414996) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369412773) (lf 109963377180726) (lf 15369412773) (lf 15369412773)) (node (lf 4362543153) (lf 139651667968076) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437)) (node (lf 70927023743041) (lf 7674638258362913259556) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1204363) (lf 17248952513) (lf 8707755005684329529380) (lf 1204363)) (node (lf 12416508069) (lf 131955086458956) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565910847266820) (lf 130852286586990) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041038983332) (lf 1130533262801600592) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3424565) (lf 9445669815625443835960) (lf 13624254603)) (node (lf 34637770711055) (lf 7895918118056491204636) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1153006726154289164) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525703317) (lf 3342697) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 891797948437413910) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057856721) (lf 9076680867865308987406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221203) (lf 139648446742556) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 105565330604086) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1044931880975925296) (lf 15101304989) (lf 15101304989)) (node (lf 17248985273) (lf 6789194535126662774806) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 9076861023945032040484) (lf 13221568645)) (node (lf 15637881009) (lf 7084252369413516525592) (lf 15637881009) (lf 15637881009)) (node (lf 1468229559387742214) (lf 1130504670667014152) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577847527) (lf 1153059508886437992) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3522881) (lf 9445669822222513602628) (lf 112711552835717)) (node (lf 35737416622125) (lf 7084369465202851627036) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 936833944174329870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 9002902895471056437256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 3277175) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843415) (lf 792723704772952100) (lf 1843415) (lf 1843415)) (node (lf 16577880275) (lf 6125057704176870785044) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563215) (lf 100067101294636) (lf 2080563215) (lf 2080563215)) (node (lf 12685058221) (lf 9298122883533751631926) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 936849887965347896) (lf 15101321375) (lf 15101321375)) (node (lf 70926889558125) (lf 9445615753738217619478) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 9076626843361478115376) (lf 2617434119)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1130538755527983112) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 1153059509691744372) (lf 1908967) (lf 1908967))) (node (node (lf 783713206178758790) (lf 3391821) (lf 8707908146763358076998) (lf 783713206178758790)) (node (lf 132504104607917) (lf 139648446742556) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1130494775867523092) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 9076861008551869251592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 3473791) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 7379517380278345973806) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1130537657895387172) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 7674728321559367811092) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092317) (lf 131953073193006) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 9371909865326282195008) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1130512371275055172) (lf 876647) (lf 876647)) (node (lf 141304358953199) (lf 9445804904922567524374) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740205143286557491204) (lf 3162407) (lf 7305793459875714990136) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 882790748511567884) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 3359067) (lf 9076861061328427384936) (lf 15944596496403)) (node (lf 64325255864341) (lf 8855256897381701435422) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 1098963531162615828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 8707908114877520871436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677893641) (lf 131951596797976) (lf 1677893641) (lf 1677893641)) (node (lf 1515673) (lf 8855301945472603127860) (lf 1515673) (lf 1515673)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 9076843000750429503508) (lf 16577781975) (lf 16577781975))) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 9298239989218691383372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 1130517868967493702) (lf 7852630117) (lf 7852630117)) (node (lf 70926889394241) (lf 9002803831672416895012) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 9445624768634053771300) (lf 1409359877)) (node (lf 11879637129) (lf 1753174) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 1130481580922486792) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 1130537660848177232) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3424567) (lf 9076861034940148318264) (lf 1155085)) (node (lf 131403519221927) (lf 9371657643955939688476) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 698140415144149006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 9445561702846107680776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670533) (lf 3162479) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 8855392005370522796062) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038151) (lf 1044920335768289302) (lf 14967038151) (lf 14967038151)) (node (lf 132506789224625) (lf 9076842997451894620174) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1071953478740197424) (lf 16980353229) (lf 16980353229)) (node (lf 2105577) (lf 9076590800270807924758) (lf 2105577) (lf 2105577)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 8560181054193896308774) (lf 11074183301)) (node (lf 1044936280432230564) (lf 8264843990133075312664) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789254) (lf 1130512367248523272) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3227973) (lf 8781713136357328388164) (lf 918828891447050372)) (node (lf 1369129474381430828) (lf 7527136358968959959068) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 8707800026287440527368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761433) (lf 882795697320525860) (lf 1761433) (lf 1761433)) (node (lf 68727329415253) (lf 7305649324896429572116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999886538786652302) (lf 1409068) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 109964048269376) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1062950677531951160) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 9076689879462610255894) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 9076689893756261417008) (lf 10134560903)) (node (lf 59926672416781) (lf 9297969744653746339864) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1130481581190922252) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 6789068426640514777096) (lf 16175145161) (lf 16175145161))) (node (node (lf 95668115988614) (lf 3211601) (lf 9076861042636729712710) (lf 95668115988614)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 882790749048438804) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946257) (lf 9445840926023005159432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 86871619387416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 8855256906177794457646) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 792724804284579878) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 8560181044298291658772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9298239982621621616704) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188989885655097348) (lf 3309863) (lf 8781532985775163473976) (lf 1188989885655097348)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 936833944040112140) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 8781325793804024987656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 3408225) (lf 9445840978799563292776) (lf 46732801155093)) (node (lf 99517816152213) (lf 105563719991326) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1153006726691160084) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926083956785) (lf 6051207674188580175886) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84122774184073) (lf 94568469331996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130537658029604902) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 6125057705276382412822) (lf 17249001717) (lf 17249001717))) (node (node (lf 1324114368627269638) (lf 112163071557696) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 9445602264933595545776) (lf 131955757547606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002305) (lf 7305739405685070168100) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 90119) (lf 141304358772929) (lf 7305793448880598712356) (lf 90119)) (node (lf 12282290311) (lf 138551351017536) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 9372081014206750490710) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3457327) (lf 8707755016679445807160) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 139648178307096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130533258238197772) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630434348) (lf 9076536749378697986056) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 86321931657363) (lf 3309923) (lf 9445840982098098176110) (lf 86321931657363)) (node (lf 134702591025301) (lf 9371810767442782191646) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 747682760361295894) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107185) (lf 7305649321597894688782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876937) (lf 109961632350236) (lf 10268876937) (lf 10268876937)) (node (lf 1564843) (lf 9371864822732938641460) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1130504673351368752) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 7674584207470803320854) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 9076734923155465437220) (lf 4630618117)) (node (lf 12416589989) (lf 131955623329876) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276964839556) (lf 738675560167014408) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 3309881) (lf 9002902928456405270596) (lf 9887797112474035109892)) (node (lf 131404458745999) (lf 6715398554930970476572) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 792718756098211854) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167084) (lf 9002893888271801679880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7527055302971760164908) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130534358420930582) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445818464106941382832) (lf 7305586274501646270484) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 8855355989767643299894) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 1130538758212337712) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 8781478923887937257494) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 9445669805729839185958) (lf 1006706695)) (node (lf 3154485291) (lf 8264852997332330070040) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1062934733338279944) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1153051257381847148) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750411) (lf 3227975) (lf 9445840959008353992772) (lf 25840603750411)) (node (lf 106114751783085) (lf 8855301932278463594524) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 1130538755930636302) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 8707908112678497615880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 3441021) (lf 87421443301511) (lf 87421443301511)) (node (lf 1405158271937331252) (lf 8265060173910305767468) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14295834777) (lf 1130517866685792292) (lf 14295834777) (lf 14295834777)) (node (lf 13724904574675183108148) (lf 7674674278363839266836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362330141) (lf 98967723868206) (lf 4362330141) (lf 4362330141)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1130537659237564472) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513899808129212) (lf 9076734915458884042774) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 7527136356769936703512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 738675560435449868) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 8707529810309797806088) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3424597) (lf 9076843033735778336848) (lf 10134659219)) (node (lf 16308953267) (lf 6715425577628246376478) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202577) (lf 7231862344203410636812) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 138550143057966) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 891803996086911014) (lf 1827019) (lf 1827019)) (node (lf 13798732086115580952630) (lf 8560226080294565445652) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 11611185285) (lf 138550545711156) (lf 11611185285) (lf 11611185285)) (node (lf 17114325151) (lf 117661435084876) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891)) (node (lf 70927023841377) (lf 6789194542823244169252) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 9076680879959936892964) (lf 1204357)) (node (lf 127005875364007) (lf 131954818023496) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726917) (lf 9372081028500401651824) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547845) (lf 1044949473161969744) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3244337) (lf 8560226100085774745656) (lf 1006739467)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 1130537656284774412) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873069) (lf 7231952413996934955016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670547) (lf 3228009) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 9298077834343338311710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130504671606538262) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 9002749776382260445198) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 9371900851529957670964) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130512369932877872) (lf 15101305045) (lf 15101305045)) (node (lf 2023609) (lf 6494001593950499291158) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 15637880997) (lf 139654083887216) (lf 15637880997) (lf 15637880997)) (node (lf 1468220762355195910) (lf 792718755695558664) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3522875) (lf 8707800059272789360708) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1130511268139532302) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 8560181037701221892104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17044108140563) (lf 3342709) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015642742935) (lf 7822230229749414133804) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150857) (lf 1153059503383511062) (lf 14430150857) (lf 14430150857)) (node (lf 16577896691) (lf 8781325800401094754324) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873420) (lf 139648580960286) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 138550679928886) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1130511270958104632) (lf 8523603999) (lf 8523603999)) (node (lf 2056435) (lf 8560172038198548529174) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3326223) (lf 7231952435987167510576) (lf 1543626759)) (node (lf 11745452171) (lf 95667712540696) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1098963530357309448) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800392) (lf 1130538762373087342) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1215997190170861574) (lf 3375433) (lf 9002947965552190685254) (lf 1215997190170861574)) (node (lf 132504104607919) (lf 116558702215196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756684) (lf 738675560972320788) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080995317913796782) (lf 9445777875628221857800) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843353) (lf 1130533259848810532) (lf 1843353) (lf 1843353)) (node (lf 16980549861) (lf 9002839851673342902292) (lf 16980549861) (lf 16980549861))) (node (node (lf 6510092319) (lf 112161863598126) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 139650862661696) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1153022668267544632) (lf 843877) (lf 843877)) (node (lf 115457138711704186634616894) (lf 9076843001849941131286) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 9076861030542101807152) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 8265006119719660945432) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 792718755963994124) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 6124994647185017716744) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3408215) (lf 9445804936808404729936) (lf 14161207443)) (node (lf 29140480991253) (lf 7084369466302363254814) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1130533258775068692) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 9445561705045130936332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 9297978767246163886132) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 9445669795834234535956) (lf 17114783975) (lf 17114783975))) (node (node (lf 15369281669) (lf 112162400469046) (lf 15369281669) (lf 15369281669)) (node (lf 70922862534705) (lf 9298113888429124780108) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 1153029267149291588) (lf 7852597349) (lf 7852597349)) (node (lf 70927023611969) (lf 8560081973902582349860) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 80273610948740) (lf 17248821441) (lf 8781541981979301953572) (lf 80273610948740)) (node (lf 11208532105) (lf 138552156323916) (lf 11208532105) (lf 11208532105)) (node (lf 11953940565911115702276) (lf 698134917183275016) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 1071971070926241872) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3473717) (lf 8781695115361749106744) (lf 11476787339)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1153059502712422412) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 8707691939896383438856) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 3195245) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 131951999451166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 1130512368188047382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347153) (lf 9076689875064563744782) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1286299) (lf 94568603549726) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 8855301946572114755638) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1130531061630828592) (lf 14832804045) (lf 14832804045)) (node (lf 2007273) (lf 7231916392896497319958) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 6789194543922755797030) (lf 10000375941)) (node (lf 15637815433) (lf 7379400274593406222360) (lf 15637815433) (lf 15637815433)) (node (lf 126458200129735) (lf 882790748243132424) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 1071986464089030764) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3547567) (lf 8707908145663846449220) (lf 112711552966797)) (node (lf 62125695688749) (lf 7527091322972686172188) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 1130517865209397262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 9076689871766028861448) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 3309943) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255833) (lf 1130500274499485732) (lf 15101255833) (lf 15101255833)) (node (lf 16577880243) (lf 6493992585651732906004) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 105564659515436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 9298239977124063477814) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1130517868027969592) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672658419804) (lf 7674737329858134196246) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 9076680886557006659632) (lf 4764917767)) (node (lf 24741897609229) (lf 98966247473176) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 1153006725885853704) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175145189) (lf 1153059509825962102) (lf 16175145189) (lf 16175145189))) (node (node (lf 86871016292486) (lf 3457357) (lf 8781695123058330501190) (lf 86871016292486)) (node (lf 16174817457) (lf 8855392004271011168284) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 792718756500865044) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 9445795890026731372552) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 3506559) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 7527091332868290822190) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 1107975678689460260) (lf 778315) (lf 778315)) (node (lf 9298262528114529304756) (lf 8560172037099036901396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6510092313) (lf 138550143057966) (lf 6510092313) (lf 6510092313)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 936856485035114564) (lf 942183) (lf 942183)) (node (lf 141304358887647) (lf 9445840933719586553878) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188989884648439812) (lf 3211559) (lf 7674728341350577111096) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 7527172385566955733016) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 7674521149379438624776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509587) (lf 3473755) (lf 9445795942803289505896) (lf 46731190509587)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 1130537656821645332) (lf 14295916741) (lf 14295916741)) (node (lf 70926084153425) (lf 9076842996352382992396) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3825410069) (lf 138548666662936) (lf 3825410069) (lf 3825410069)) (node (lf 499763) (lf 9298023803242437673012) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1071947981182058534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781943) (lf 9076861015148939018260) (lf 16577781943) (lf 16577781943))) (node (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744817) (lf 9372081008709192351820) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637)) (node (lf 70926084087873) (lf 9076590807967389319204) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 2483101701) (lf 3195139) (lf 8560226089090658467876) (lf 2483101701)) (node (lf 15637815463) (lf 1835104) (lf 15637815463) (lf 15637815463)) (node (lf 1026937276964864197) (lf 698139315229851656) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274535) (lf 1107999867945271376) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888523) (lf 3473719) (lf 7674737355146901635140) (lf 24740957888523)) (node (lf 131403519221903) (lf 6641602571436743295004) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1130485979371716622) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 7305793433487435923464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 8855401012569777553438) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038103) (lf 1130531059885998102) (lf 14967038103) (lf 14967038103)) (node (lf 141303419117745) (lf 9076861011850404134926) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 8855337975369133785142) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1130534360165761072) (lf 14832738461) (lf 14832738461)) (node (lf 17248886969) (lf 7231952421693516349462) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 8781541983078813581350) (lf 13221666949)) (node (lf 1044931881714614408) (lf 6715326495137909162008) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 126458200121478) (lf 936833943771676680) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 1108015258624950299) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3293509) (lf 9003074065242245660740) (lf 918828892453707914)) (node (lf 1369155862660497452) (lf 105563585773596) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854109071898083468) (lf 1071941932995690510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 8781587002582412951560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 1130511269615927332) (lf 15101239497) (lf 15101239497)) (node (lf 68727329415221) (lf 7674584206371291693076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999903581552459926) (lf 116559775957036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091037) (lf 8855337980866691924032) (lf 16980091037) (lf 16980091037)) (node (lf 8657838173) (lf 1130533261190987832) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719085) (lf 9445624760937472376854) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 9445624775231123537968) (lf 11208302727)) (node (lf 33538124849165) (lf 7084369463003828371480) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974505) (lf 7231790284410349322248) (lf 1974505) (lf 1974505))) (node (node (lf 783713206178758790) (lf 3244369) (lf 9445804931310846591046) (lf 783713206178758790)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430984) (lf 1130511268542185492) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 5534689831825006821388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551489900690) (lf 94568200896536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515703) (lf 9297978763947629002798) (lf 1515703) (lf 1515703)) (node (lf 1810635) (lf 1130500274633703462) (lf 1810635) (lf 1810635)) (node (lf 65427854778423) (lf 8707754996888236507156) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1315079681447600132) (lf 112162266251316) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12819292319) (lf 9372026958916594040896) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 7305658340891777351716) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10268778631) (lf 3326247) (lf 9076680890955053170744) (lf 10268778631)) (node (lf 6936768500368374268044) (lf 9298077831044803428376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 1130517865075179532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 9076473698983914684424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 3490145) (lf 9076870070726705397868) (lf 46732801187861)) (node (lf 134702322573461) (lf 7896071241543333707806) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832804037) (lf 1153002877058244628) (lf 14832804037) (lf 14832804037)) (node (lf 111225898279995991998988336) (lf 6125057700878335901710) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101715094462613) (lf 95667980976156) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1107976778201088038) (lf 8389402717) (lf 8389402717)) (node (lf 16577896681) (lf 6493992586751244533782) (lf 16577896681) (lf 16577896681))) (node (node (lf 1324114369164140550) (lf 1572928) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1153027620231151800) (lf 139652339056726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549)) (node (lf 17249067249) (lf 7674674287159932289060) (lf 17249067249) (lf 17249067249)))))))
set_option maxRecDepth 524288 in
private def p40875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2940c16f00f149fe1909254a4fb22c448a8648a4f7110422d864d0be2402293cc01f00363baa93bc433027e49d692688c8a4e7189c2898432a4e3490c026926f922649b603c926b91f220ea19dc63b00c210f219cc339070a0cea934c02f244d499e02781b5027d499614580dca4c70c740ff91e70c9d498614681fd0192497e43c884b9266212a92ec5230879496e007800b02b54966005815ca4af07f48fc8078a4ab187c02a81fea4a7038c0b6831b03fe49460a0924f90f6493648f8858862f019c21d4313862e0df4189524b8a4210da0b1c5610ab60f843ee415f82c6004c0af51ab8ee646aa924c0e702411abe00a80af22451aae35785df0d55491e4a48885924e2212922c1ab01ce448a921c61d0c9949061238298a47f184c0f944fd89fa15da91ec091017107061c0837b0b6a070291dc3df07c6084291cc61303e6043408f8017015e109a91bc3dd066548d6073815ca23f0a643d4911ea32346441a6522391622452441d223110548ce9108650a4634884326522f804a09840f0522d81ce049a915c09101b148a604880d4a44f024405e5223928a254289bc199226e15da087c10f2445489631e821092b30dc420148af92b20de445b88ae92770c8c44ec95312762272911c59b2219488648591cb086106be0cb81aea43f0dc41fd521d812202ea90dc19d032e02ea90cc93f1251485e04880d6a42b1f54365424b8496005a909c95d12b607244b952118862477c03d520f809a4782906c31d03fd482e3158430a413108c0068488a40f0164219492b90de247c495520585be0e62901c381072609fa900c03f024547fe31c85e8a07b012c026903ca3fb05bc190807323f707fc8fcc6d1106547de077851b09d547d614689d08faf1f5c06e51f380ee21ae43591f1927e20d28f7c90f23db24cc44751eb8c9647a60fe91e78da2242a8f2c93d1115478e8e588daa3c310c403b91df918624f441951dd88aa112461e51db9b8e0bc467b51d9928e239e49d88e6924b1e9c49251d788ea475601a8424a3a728144c881c7135547462f487af0e6a15da8e7c3c507e91ede2bf87b6a39b21a48e5c93d118547262b18575096d3c8e0ba816f02f63c8a8e3c2a90d9d1ede3d387b692e325c44b2813b12b947168e28c2302d2307a8e2c17502de332a398c7af0e61470e2f8844f08251cc63988576a3830bc42f991bf8052078a606c349181721d449e88a09813039c09140c38b760f9c3ef40bf817e0034061490387be240a5ecc3db0f5a1da440187dc8aab0ea434087ba837f06640df449d8b662f6224cc4990aaa12725edc5890cf624925ecc7ad100e2f5e1ed87de8f8f1f1c5ed8bd70fca2f623e3c7c718161fa460447c78fda1fcc60644058b3a1f1a095c7ab0f8a1f1c39786090bd10496092800f0255100e202837b080546f601f8420a37720d4410c0091042207a8dcc66f091146ce03591b2a36f1eb43b487dd0aca1ce28dad11711f5450e1639142a36714a48b451b18c0a107a8d7c6e50c32193a8d6c5f303c146ae1f087daa3531c4406e51a78a4210f28d2c6190dc2193a8d1c7650ba619328bcc00122f146861738398a33f0b7c19a519d807e049a8cdd1831145466600a815ca32f24f4485519584aa0b628c9c0e702c11f863d687e0a32324448c7c91f114946360208016895f182c257841ea31311748be492da3121932429c93f10a5247649e891c905320a4496518b998232fc2bb5189a30624328c3c6130082108a8c2c8f9117d460e49f886aa303148c2308438a2ff118c8bec631087545ee2918461087921ce073803d0616049a416c82d10e5026e0ce809aa2f317c43269151082945de31f82aaa2eb079c00b51738cd21b2a8b8c61b22a545be3d682110c7218f43f0516d8c7e10ea8b5c0e702b504761dd81148233047408780168217042c08c8016822b166c08a51698c7610fa8b3c63f087d45660cb9158a2cb18fc1085163917a210e4998842a2c30ecc2005157832e455a42ac91f10a924664998918a2bf164425b515d8f561f1a8adc93f117523b64a788ec91e7251444148f1920223ca417c82f11e145360cb914ca2b3167c8abc3b1035d455645f88f910e106b62cf81aca29b16848a647db8f5a1f6a8a9c0010be2104c3269151917624fc486514f8332067406b514d877e06ba8a5c6690d4d248e16591408dff248c37f4895912a24ec4a3514984920aaa8a3c5e50bce1b2a4a6c5dd0bbe1b2a491c94d129e248a896c3a72259451688b8940a2870ebc1fd514186de0fea89fc0b3035d44f61248284a2430f0c890513b83ca0ed413f513981a6070289bc0ef037d224e4a28892a26b138c28b5133816a07c4143513180d610ea897c67d04cd44b62c6867d0f7544ae16f912984920ed41cc5127928622ca892c3b7022644324b4c96903a2261a891c1af03560edc093512185ba0c8a481c199029206fa45ac60f08491b4e43486d1927a21d206ec6d10bc61b4a06dc0db00220372418c95907ea20c445a481d903a240c2ed511f8fa22554443c927110d44760738016a23706640e0511983d60902492c6ff0f7624944a1c945128521864a7886090c7255c4808862a22f253c4a6511586fa0cd2889c36322230eb41fd510f876a0a020d6c197016e0eec0d74115832e04540d6510d832e06b2885c4850969442633983930aed) (ReplayFast.packedGroup 6 0x247c464843494b34adc022800b20220204220901f088e40243d1878b0f2e181445484251ffe409c8128f3f06261524298817905ea4c9c52c8fe10a2601a47c3532782f20bd46064917927e245a95bd01f0f463ffc808901f0f161e743cb92b71d064c9c11b8feca64f407c3cb90250f3a40a43c590270102110499493271fc14ca61f78059063a483443a893d11420d1c17a930b1e7d4c9e112901ea64b17ec2778746a56f409481490271ffe020480f804d088e4adc80488a91e7e05e417a93251fda30349938fe0981b0c74606920ca64f087c80f532582f20fbc1a688a5123e20e40395323819a211e49e8846a5e309742fb849725e14c86026816b01c6494298fd1e5057d4c6e00a80dea4a30c84289925125554b2643a893d11424b02490c6b710fe22c449048a98c0a22a2497c87f0e8e22c449751f180b247c295ac3ed058122a628292b48beb253c45483788103407c2fa80810f4601b47f080611d0601ac7c380451ffe05cc18d931b25914c7643a893d106601ea98dc06b00c201b47f08e831ffe01140338f091f0e05cc8fd8629204e0c6c98a8fed0c4a408c386828b01ba1dc498cc663262f18c421b5315851a4b2603d92c5a3f207e26a3c3db100a10025bfcd4723ae4022040d01f0bea1e8c04048bf8366036a040d011117e017402f80811fc23ffc7c3831b08fa1e2c962408180ba3e1c0408b7e917f404474188bf00d24b2245fcfff008a3e1c3c58797204e40943138513063e49cc39688bea627180433487010d514c462f386cea61f0f640dd530d86364aaa985c187257300c404545f58bea3a0c80f92b9261318c4235843aa5eb48343968765126e21fa962c33914c305c453052b98bea3a0c80f823920223ffc3ce878b0f2e40a481390250c4e1cb432f8655044a08dc7f08fed00b20c74906887f10ea22c449e893911164bd43b090230f964b1406e902105164ae2983cf3f1ffe409418982f514a92dfe7ff878b0f2e14f40c39027204a0c4c79f851305ea2dfa982c1771e7d47c6955920d063247c48135303819a212c46353018b3606aa97fc5df0d9d4bf64c389fb076206a297dc1fd058247968f28874a5f30dfc1544857927a215a97bc31b03fd4bb62598426a5c700ec97148bf919622fc3b24d478a0a141c6a3900886034bb493b42fb86020bec1cc52cd809a4b3403c52f58f3a1e2c3cb9029204e40943e6872d0ec14bce0bd8078a5e3199c34252ef81c60502976c1b3242d4bae318846724b94ba614580d8a333466406b52e7864249cc9559299a532232a972c60100761174971c4b3084512c625884a50aed47c62928160a34f18bc23391a68eb7188c21845f5a03e1d6c2e7878b204e17d47f091f125bb1e8c7ff51f180960c740ff8875127a20cc95b80768beb47c431985f5257640426a3c5fb204917d602686330f16409c2fa90210bd6174c2e78d47256e1e743cb8077205220f441d92c5116223e44668939112210cc93987610a1e3e1c18c82110cbe087c1458fed07de0b0437490230cd20a8c36585e90fba46dc17492dca5c31da42f445f58bea1e5c81252df86320d2a96ec5bb02c94b6e38092ca926f22c449c4905927e24142ed48bf91f224da414c829117d4b664948744a5af05d479f52d582de3e1a3add01f257a1d6a969c3f120514b46025920d8c52483203ec6690d5101ee03d800100f94b3e01084148eb7407c808875b25934b247f052cd907a22c4466920aa59719a436752c9809a4adc3c587a300ee409c7ff883b063a23e443e92aaa58f05fc8c952b38e0218b4367475b8eb6407c8f88633202201343008d47256e1e743c5879700ee40a48139025106a20f441d86270e5a24fc45888f91252233449c889124e610cc7c3850f258a1d8418c8211043e197c1458fed07de0af416082550dd2408c33482a30d961a9c3ee87b30b761d140b282f525654b163e587cd20461c048b952c384aa1aa2960c3ed06951d6e80f92bd0eb547c61118ffe84a309441cc4767a3e222ea3b1c7670bae1d8a95fc629064207fa95ec6312577119c21d475ba042407c3ad9010a56b00fc95a52ab8c5607fa3adc04d256e01dc41d88f9112220f445888cd106a24fc494875b1fc21e2c81392731f0e088c7ff879d0f2e40a4812872d0f6a1d0c3a284ed05da0bd479f821f01ce06047f6812707de1bcc01b92ab05854ae637983ef05811d6e02692b700ee20ec47c887d107a22c4466862b0f16409c93981ff1f0e0c6418e875b030a3ffa95bc0190042007495b475ba04e18ac6a38835107a20ec49f88b111f22414466887d086607fc0fe850f0eb60a2c0af85db0cca199c811862d0d9e1b5438483e70b761f7295bcf3f2012141430292b588e610928fdc173063647ec03d52b381ce3cfa958c28d03f94abe14580dea55b232c94c81fca557097477552a9806e3022953c3e70b7606fa952c9130c9949f693e887ea5470c6c17a8c0d24a94a86005860f253f140c212529d8a0a048a136c27704da0e6294dd15b1189493e0b8831b027a493c0ff529991f221f294bc56709694a562f6864ca52720f44589291919a10c228fc6350ef6179c36a451b8a3e146c2bb528fa396242a946c28f03f9475622f91d4a51701b48b652898e5e183c2f4527580ae1114289927324ea0502943c1711ffd4a16307850323ad4a0e0248141000a)) (q (ReplayFast.packedGroup 6 0x49dc28990270c7a257445dd23b0375207e3b18f3f1ffe21647f0821d1fda038c040861d117611d440f48bb9ffe3fb41f6930714ca1e4c201485981024b9c951935f204d207e80485f10056207c42c9027244a0a9481186e50c96243449f88bb082a13bc9af4859863e49d240fc0810be20c64104820124ea409c40f891f10b222fc09e481f81021874488934b0c950c0679f80e31ffe0204808861d0ec60c0410e8fe126a64a8c9278877204a06cc0da893f250a3c2440f90090056002404680d686031d8c0448f3f01c63ffc04090110c3a190c7f6823d07da3a0c4d08eeb0a1e0c024d0c12d1a8a3c240da89fb261e2682775c7630112038c775925d054a408c93d9027063e144c5ce527b87da02048d78911123e22941a682f526bd4976040861d244a48a481381b30a2649da775c20124553a0e79f8d451dd6068497e46af8b3e1aba3b1ce8301020a74220844d20221d8c022804b00923f847c3863f24b91d8e7418081053a114c804844d2022110496a8fed0ec64a7c282803f084a17743079025086e143c2908523204e3e1c30d92d70e5a1d9449a891f10f6495493d529f9d06020414e844d202211044538e831e7e00743b18081053a1134808844125aa3fb47c380e302d64a7c2878521204e4b5c0a08859123e21ec92a928b1fc14a7e0408e83053a113480884411272409c94f806d1fc24cd493f529f81023a0c14e844d2022492e2208438927318ec92547639d06020414e84532012113480884410ec6141401f84250bba4cb47418081053a114c80487630a0a110401f84250c1e40942ee844d20223ffc49c850f0a42409c18f92f526523f8249cce831ffe05cc040829d08a640243b18505088200fc21285dd089a404421e806700da3c247f0861f26a621d449e8833036a01cc002924e8ec70a742208e83010211348088763114f148c9ab47639ffe3a0c79f8179053a020422690111f0e038c94f850f0a42409c30d831f0282216442e885b123e22c447c89111272229c3b187650696174c3968649204a1fb49b1529f853a11040408e83089a40447ff8f3f02f2114c8048f8726aa190c21e863f048123964a288e4a52301ac8b351a38e6215dc41dc0ef09d5142614d922a89fb142427e429da5aa3fb4741808125220a7428785210a46409c7c391a31ffe4b5c41d88b1107a217494f52d7864249ea94fc16f2505468e18f8173107622c49ae483b8c36468a14ed2d51fda3a0c14e883b009649ee10d8fe090770a749488e8301024da47c3883b24f6409c30d934900d602049638319064e3f849b681fea4f720ec94893691f0e01ac14e8e8306524b5c9b3483ba5224da47c3806b053a0614040883d10764bb445888f91fc2245443e861f03fe0c640b0800f0c9a49ec2f585ef0be2409494f9008a6e713bc20a536d90fe22c448a864d0bde4db29b4ce8326d205bc9b35369853a020441d88f910fa4bb47f0927f26771e3c81352ed853a4b5410d8fec853b3ffc9b4929125aa3fb47418081107a0a7445880450096012402389151fc23e1c784863f053610f49b0933a853b4a4496a8fed010220f441d88b111f2245443e92ed00d60a74813861b241a49ec7f093718c7e10f214ec0810c764b4c93d86190c3e408c14e8fe0a5db20ec47c887d107a22c448a929101023e1c9a98fe100da18fc976843d26774cec81353538c3e4bda976d353252340449488e83009a4dc446588f912264bb493c8076a6e33a0c026808126df187421852ed81024d3492190250be24024281803b25d94a468089291010220f44588915269a4db63cd9024853b0a749b052d7a58e4b5a9b5c75b052e4ab29b4ce8302f64d9e03d8e82a5233ffc741804d252222c441e936582f601ea948c0810c3a4a429b1c79320514d86034833124494bb6040861d24864a542f592ed20414d7e3c09024a347245449c91a2a6bb20f442e9282a6a718ec9a9535b89661a929acc6f90c9d4d5e0358438a6ab020403692a11fc24a8c812535380da10fa9a8c61f25614d3e2f886190dca192a9a6c5ef24854d2e04086d70de21be437290212052408c90ac66924294b5674180810566190c11f82450f421e3c3cd835f06ea40a481390250df2186c2f786491216244c49e88f9118620ec9a5901100da18fc997806d0c7e0204813861b0bde40a437c8649122623e441d807b269a148c96a534d921a24fc45d80810bde10f422d9009004210542778f3f268601248c98f86a697020430d844d009a10cc939850f1f0e01a40b080e726933cfc9a3c01d268b05d403c534380424d06489933f91f220ec03b533da2a2490a99dc61b24f54ce63df86a4a44720f4911864aa66f488c41e501f8de2192a040c0810f46407a99ad1f900e54cce43f85db11622422998c631265d4bae03592ea89f713ec2bb532da2623e1a969c06b0a5210f2929c05524a5302e605834a94b318c4995408194b2407c318808108824b4c995c06108754b4e9958fe11ffe296480f8e83265a01ac7c3831b02e64cc4813804b241a21d449e88a106961e7496953318f16407a997c44108754bd6025862925e94cb652c8081088245f480f532ba03e2964318808108824ca6036843aa5bb0fbc1a552b791f2229a52cd01f25ba4adc52c8e8300be3f8402e8f87063640443158045203e1e2c3cb9027204a144c3968765126a) (q (ReplayFast.packedGroup 6 0x39246ac94511a921464a788509133253c44c48df923e24d2433c91f10cd22b649988de90cb24cc4324841927e210240dc93d1035176e48485da9157241c2ed455991ee1562428c8f50ab10de64568378904b22ac1bc40e590a20392004c8250011208e41180089037206c0044827904e0022415c82b001140262f386a69fff065c9804fed8c6e10da3adc0530eb53f8602c92aa9e7f17e49174f0980b2482a202c7ab08093bae1eb914297af1eb45eb4e8380d6460249bc06b22f503c60cd80f08e731ebc39c47d98f5a1f623eec7ad0fb91f7e3d687de8353065c0d441ab832e06aa0d8c197036119ce3d886728f8b1eac3e247c38f561f0a3e0c7ab0f8106f60cc81bc838706640e141bb833206ea3e4c7ab0f91229631d92d281871eb4061488f80da459242dc05300b23bfa3b1c4ab08450206447853901010c060ac820101b502063b18eeb20220c0402c8fe104423ffc10e8fed256e216c02e8081011600d4018802f201211141f68e82911f3bac808830100b23f843b1821d1fda08847ff885b256e014c78483ed0102187402e92c10116110449b847524864024487891122f224cc48f84ed111e229479f8161002a036414582a520461b941604f3f9dd6404418080591fc21d8c10e8fed04423ffc1f6885b256e014c784805d063208041a3834b01b20bb40bb8015024e3cfa960c00d001e03641008160a56f1d8c0c1885aa053051400b4eeb9dd61d8c42d902780ba409629184389f0f174435b4eeb88d21d8a48ac5f110ff187c40f81fe90b71d8c43f805f1f0e216c02b90110c7e10ec3b18f8710b6015c234901090b71d8c43f805f06023bac31f932e851306d41f6814306964adc42d428385060dfc144487f9f0e3f84812876300aa0c04040861f16fe409c19090291fda495443f88b1122a1d8c49b80810c921b949609022a50f143c21c502984661d8a812cf871fc201547758441250e3f847ff876300aa0c040309025249e408a812c31b01021d8c02a83010c3e24dc92a887f1162245432480610dc240a43c9930b204a4a8c79f52d99042243296bc08f01994b5600a80b89dd73bac7c352c188d24a6e030924f8c6e10ea8f8c06122d93bae3b1830116fe409c49b80811dd6465e30d881f24fd3bae3b1830108d201848b68fe096ff11a4290833a918719a43524875a53610c242cc61d1186465c92143018ec647c492791f10f1e409c3d090290ec602048088859088a402401a8441126e2dfc18081670c3a1be4324890b127a21d493f8eeaa53f182c9714859926e020442c9010a2570f74895525185164b2a8f8c3011ffe47c422093050ec63ffc0b3929f24a147c65bf8fff060240448f8930496ff0c0404090110ec63f8402f8b7f08821114804876302ce408601a808a96ff408479f8081202218745bf9230a4f71c0c365525182e23e1a450c0e7114146461768126a0433f848c8830102ee3ffa49bc763010217bc2f89025250a4022461c875118607fc21983191263143c0b048a186620582180c30120221d8c0c392510882020422290090a0a475c305929f1f0e4084942902516fe187493d8fe111423ffc3d0878f2052409c3da851306421cb442e876501c224c48ce893f05da4b62450c0810c3a49442208445201214143b19285204a475c305927b1fc2061c94f8f8720422dfc018831b26a621fc43a88b1127a2454450864906921bb41769029024e1e1c0708937204d4a7e0188a5aa4f71d8c93bc1870062017c0455275890e12ea928d2511fc247c493a8ffea3e32dfc3b1818701021874326890b127a21d49a98f8700ba039c8f852518ec608843b192771ffe49447c3876300be2dfc040861d0c9a242c4878911127a24cc48f88c3111e229493990270c7a1e1c9a5902907de0d2c18c922505160b02928c76300be494493bc21d1fd949465bf80810c3a49443264b7f8ec602042f585f116fd494604080e70ec6061c30e890b122224f448f88c3114a10cc287816106324b028f4d1af051e47a2927c2331fd92176396851306422172180c081202249dc222900908820c049278fe11e7e49ec7c380e324a24cea93dc763006a062c52d51eb851e1b948f55277a0220c049278fe124eb49d47c392e7267549d63b182331fda062c040861d00ba1e6c81285ef2486242c49e8875118607fc0fe843306320a2c146850f1e1249760b0801501b1493e180919184421d8a494c09901b1228e31a86690bd10c067ff8f3f0102404430e8763060211148049285204a0bd445181831f0e038c49b902712524a8c7f0492981023ffc808861d0ec6020494290250bde08744948fec926f1cb418f851310bb05043b2893710b9228e79f8fff0ec60204808844520124a1481282f5062600d422088a31fc24a8c775cf8714b7017404548a381023ffc3b19011088a402494290250bde187410e8fed1146409c494c78720521be41f791910c91228e3b1808120221114804821d1fda3ffc94290250bde190c3ac872d0f4a0fb4529834d102a228c52d893f0de224a481087470c1613b48eb4d458be248c24d0d20d103f479c32643018ec60c047c38183103e40244d0901094cb003406c49a1810222fe2f888598c3a48c240fc763250a11d498343019ffe3cfc808876310b23f8402f8f3f01c604b47ff8081202218746a2830110b23f8440f8f09036a) (ReplayFast.packedGroup 6 0xc6443f4ee78822105424584910bd640ac13c870700f93b8e004808301121104040901d25c611d477190151fbe4de47ee4ee39dd23b8c7738f090be2472c917c90b24854056047805126aa48bc803802720294b8e8098fe3245e3bb2969c669251148be028808f1e124a6446383191096057c0d980caa03b11a400450159f1622e4368881b03fe03847ffc31902c13f9e8f184cc9fb717bc3264f8b804e4b8a7c0c6fb0ca13cd62fd84149e1b24043c78f1090cf1414212400980122832267c6f71ff10cee2f890108013020426780091dfe017c9b8822525f9002696984cf1dfa020419d87a3099e020400492d31dfa0cec80c932d11523bec9428f0f1e060c4c433433ba5fa3c2c978806106764c1430f92851e223c3478783210dc617bc93e9254899f133c11284cf00be4dc4004808120423cd2144c171063e144c1444f3b86f60cf2790c0350c0a108a433c16d245d133e04092d326c63cec0048f210472133c4708fda899f3c8411c823710ce00d43028f8108464a7c2458f8b009e3fac80e9015036a0a3437a84ce90cf23844334f81847208dc30288a923ae3ffc7c08f8b8c5623847f3934b25d93e067fe936b02e2256a790c2391f024dec94288a91e423e2c189817712c54bd62b385cc9e774d8c040930125a64d6479d823325ea4d540da92eca6ab187c3159012a6033f7c2248fe29e7702049b1930125a64d64004831b26024d640b881b512ca3cec4ae48e182e225b2427c28d2285133e06784cf109e238251fc1b5147d4aae1d8910c801300245064f7f9efa01447c28a6f1efd3cee1ef81ba95d70c6c94c484585c203c2004d2d3010200249b1884490cf3ff42218ffa908b4dec99681b5030e26940dd81bd26da0dec1ec855b143e44344334009801200bc969808115d63bf479d884525f93cee0b38061227e4dc47858eff030e062c9428efb1e064a8c7874aeb830e0024017884503164a14189936325a602049808aeb00be4d5422492ab1e812bae94292d301024d8c0c5831326024d640da8aeb037a06ec1ef85bb0a92475c2f085dd0ef622ec9aa8449143a144c818486793fe21360ea898a83b7167c0d5400981024b4c004818702ce076c50648498b9e104a0edc1db25e2406499641dba6c64dec027937708863b9c79d808f004606840da80cb109221344208867014e130c0ed5377809e401c774936b004e124c04781b5014e4ddc41f537b9f0a110c7c153798c3a014c013887525c522f645688bc93db0c6c4f64f8d9f123e047c18f8d1efa17c4028894ea6ef211c0654f8b9e423e0417a8f8aa6eb242c328c6510b9e193a9b6c5b503794dae77481a11e794da60718023011e2082004c00914194d9e28588b4a6c7018421c501980c244fa004c009006a21163028549084900269698081108a018402f800925f92bae9b184491e7a2bac80c5363a05e3d04575c2f515d54d7e243809aa6bb35046a18576a6b33e242248f848013062c980818702ce4d5422480531f123bb47f18f410636038c0da808f004604f49268008908b020442284290892061c0c592851e824c0418992aba05e0bd44f04845806a4b4c0409359108a10e4783484582ce10e47c28ee925ea061c0c5808f25563cf4980802303420fb40da80a7108a07629acd2d3010208cc10e843926ab059c7c2901326023f7c0c392851e7a4a8c80c53519f020c84802534b836a3e029a4c31b063a3e3299dc49308254b4e02e92d322f600c401a800f030605740b083df223615942ad85b50aa61e5c286532d9e0e110c78252d3810245ec01a8a0d00ba4b4a993d151260d479e8f39306a5a710e479ad2d32026113c8034ee5812a12948dc482b9fb220ac94c8f3506324b1a415c85b1e023f647728f092532023c01188cd063220ac0708160a61f01449a8530d8c3e07f2983c5f10c954c1631b843ca60340042248ffca5fb3c2c2248f06a5eb3fac2248feea5e33c2c2278f04a5db014414681fd24be033a973c6fb0dd640b294ccf0925323f82971c49323854b4e224844320154b060298a6ea55b4ab478452b78bde1942955c48b09261254803901524e3182c211526380a6291e30e86fb148d498637d86f52055495e32d878b0f2e491639c85e89e6f20542014f3590b63cdc77d8a6f1e6948be17a8a56a4170f7c8fec5b5223547ae40b8402a03b17043ce901c908b219c42251818b2a06aa8bdc05d0306022a8b2c2972287033492f81fc94df3c24315828d2559291e21891cb1216193a51eca6f148e071c51e513f8c6210f289cc0c710410a260278288a25f01248fe512d80a24982891c61f24c544860259256a21311349385023832e49125edc7a717b5407e0cb9122a023187c8f54c0d8bda407a4d0c61f26b1253e30f89a09177066445d49458c464daa49fc04b181924f63d89108926b0ea489748a180d22282499c04726a1249e18e92f4923f012c99349098dbe4bc2483c04b2561240602c92e691ff016498645558f4e155247cc59f227d1ef63d387bc834706440d148f7868244820dbc193036d23d61f191388fa71ea43e947cf8f521f3a45bc7a722591ee63d387b88f771e9c3dd47d18f521f4242fc8b710bd236648088fe9163240446c482b916220aa427c8b1109d20f6458883c904f23e441348cb91f2232a46bc92711ad234e49388d2904b251441240e5928a)))) (q (q (ReplayFast.packedGroup 6 0x3c2e0be8fd300aa245618d89148a1300942f9904d0c3e4274280930721d62434485915b2306104c20a91c103c2078c2768f7701460bb40188509002a049c044817d1fa60ce44f645098062016c77490dd08ca022c00b8107130d043e0178091021e43ac785821d046608a482690350c3e1424860844f1fd1142684e805b0a121104783c08b02ce060c0c392851fa63ddc95191028a1317cc30f909d00b6192c486890b1222460c774918f238243747bb845f26ce022c881816702fa0bcc1a4831b1fa509de08983b70b3e4432087c09100b63d0487f8619005e1424045821d209a08cc1148f07213a40d47f590c1095649a490e8421002e09dc0874feb80b63fa422290dd0306061c21c8fd31eee143c9294fe9805a17cc325890d22b6460c20981e10916095493445098122016c220846508e243748608fe71dd214248264fe78be248ba783c09100b60874826861f1fce1104783847121ba4304774890b25e13f9e02d80911e8243fc37091050dae3e262e584de9f0b12ac2704f41853e036279ec229206a3c462f9864c9e0f016c2328f0721d53c2e02d8f078df641bc37190ff1e0b0a7c9154f03806600c401790351eee3be47c5850111821bec416906f238208cc84e4f01805a10540f184ed23213bf630f8f04897f110422d8461218243ac3719306897312e42af84be9df71b447748fe1002a3ffa09cc62b00b21b448e58ee91fc210cc046813910353bb63158059051e4ab2774c62b00b229be36892e903f9243e34f8724917717c499e8f8a8cdb0a9431c82108a034c9c7c544fb87be0cda267c61d24410a2628084fa827b038c0b6813c819f1d242f440098102002426780cf203a3c1c33682891dfa015c02f8441044a088410e8f0b1e063c0430e86fb0ca2242c48891cb231e49cc2198f110c7a22ec0b883ed12ba04ec1a54289819e19b4267805f001211040408225044208740438f0b1e063c0437d83ed0ca2243c48891ed231e0b0414582890c72084418c834b068e05dc1768efb01ce291e2a2812686b30d641fd466d81120022049c66d01252386029875b05224c0a464c2df061922868a886508d6f243432344d19fce10c2067c4cf0442033a195c2910d6d0a2604092e705121c9c510428981024b9c4ff8815144106962858426819f06940298081099e00242208225043a021c0448475065622fc8008fef019e291c144903109a223847c444d191423d04265c17712d90a261f68053117e189c21888c7109647b445684d109961b5c93092e70916124c7769251057a033412a808d0179033e2678225001211040d2808100a6087423a832b117e170406787872065033e0048089010e133c10e8225034a014c040805f088211d419588bf20023fbc81883ed0512189c7c48431118e2324425918f148e29bc06780cb051602341088319069605dc88e8f4094df06cc0e692df02bd291e1028639205a0cbe14889d08657402c5238fe8834b00245378ff11fd6407404084cf0442350c6a086fb00be11047fe865107da2434487891122b647b48c78f8b05820b0c774828b0522095401790170c720844044831906960d1c0b8817705da3e1479e9249065e0cac0d283990ce2024e04982529fe311a423e90129fd7133c02f821d22ce3faa7f1c3d908013f7e2fb808f004e0974054916308253f7624891c2917b22f42664a6f88d229ba7eccf0923c6132a7c6c3e107313dfe8a3877a9e1f164c3e04f0d8c161a9277fc5ef0c8d3b8e02a935290b718dc21f44cf8012198c004885b099e11047858fe31fde4b04771482b86be057a267c85b047a002404084cf105529be23a9006899f110423484cf1dfe3c3478344cf809e133c7ec8a471fbd133e6a28feb12023c2453791cb12161e2426786509057216c004882b010129be028901b14de3fda782d30f0df6479a415c23d01060224220846910563bfc7808f070df63b9e7be865090573dfc4158fd924c63f7a415c0510c3e35147f58f09128a20ac8e58ff31216194432692950dae1bdc2f585ef0be23fc47fc8ff51fd219a43df935a9a8b4c3c37d8ee690b70024220823310b635147f1900115d63b8e23490129a8b216c11980090882351477f8f0300aa0c6c43f85ef0be23c3c9428f049a8b216c00480831a8a3b8c30b861d087e3f7a771c4751fba17c402784410c9a242c8e5846908623f7a6a2c4751a8a08cc7fd85f10c3e020c220864d232e242c80291cb1e1245a47fe4d45809e11049a9831b10fa232c7848469122a401a42dc00908823b8c77f8f0b0c3e11a4783885b08ea35147824f839e7222e27bec90b1e73472c7844ee78da24dd2771c00908823b8c7c48f7d0c3e3b9c7c28f092396242c23a92f11f053b9e11980830882117c8b48f8c9dc708cc00480830112021c22080811dc640749718f3920263f8c800900b00a63c244a29299118a40b418c831d22b6058481880e71e8200ac77384ef0f0240ba79ccf391fbe3f7402988be9e7302049aa900d1ffa3fec78485f1253223148e5831922b6242c0b09307002a039c3778f39200600ac13c934aa01b0144806816106324bf40ff500d80a2039c97e920d12da40340bb8f3ca697104c24580bca65b0f9c980c5bb2235403678491cb121619342f785f1201a1e0480752fd90fa1b44465890b1e12401c978c5f10c994b8e23a8008a02b) (q (ReplayFast.packedGroup 6 0x3f4a284c45d084511f60468ed50882112c2238ff28273011c09c4239811a05bc76a41398eb6477c03a408d8272023486e8061005e11f484e818b08d2022a046c47d213a023430e9006811b11f484e9007027200bc23e909d011a41bc81782390022017c02d904d1e3e4c3c43b86d12306242c7fb90eb08f608b481a8509088a43042558421017a141412a8f77005246b2284c08d20de40bc11c805f209a016c78f881f261d08e609c802f08fa42740c5808b205e04e4046906f088211ec23a90eb21823fdc284890b209a1b4402c92c103fa3c7c145922a827311f484e808d20de3be452c8fd3045a08e4110903521ea413412c80250c3e01548d688690da24ac478f805b203a1104234813921b9407623e909d04424134046906f14b23f4c02a823921ea187c11690351df2009412c91ad10d21b449588f1f00b607f4145818b14ca022a7fbc6fb0892192a52cca591df13c1e45684cc94df06840524a5988fa4274046906f045a08e4110903521ea41342f982590c3e40cc434886d23061b448f6890d261e3c7c52c90eb0df6192c15f844108920a3c86e90ff0a463fb252cc47b14de22ee74190dc8a13113c04688bb20dd11f6284904d1e0e43d423e8ff70c5629627fbcff72039458e0098f40a067009412c81e09fef40cc81a85fd0bfe3fda819cf07046243d280ecf0721ea142482690331fa63fbc43b9183203a3c1c87a916321824a1445491031eee0bd48df51639e0e43d401681e305e61e5c88150339e0e43d4046906f0a1241340c192eb21ba01648198f1f256221dc8c19163218208c481a9169005a3ddc0f1803101ce0bb417981270a0e440a8b4c02b05e2078a8b1cf0721ea4a1445491031eee08c417a91bf206940ce78390f525d6437423e8509209a29be02c805d03060234837808b001a0064019802f206a3be412c81e114de21a27f7c05525ed3c1e046906f0a12413430f8f0721ba01842348ff9205e192448586d11fde01548138fd2a05f17c42f78ff7a1824a148814fef8c3e07f41478fee9e0f1424826861f011a41bc02c8ff721824a1423a91030bde40bc22490eb1e0e1b4448586490dae1be47c49104a05f3fdc8609285220617bc23a8509209a016430f864d12161b447834ff78a1241347f4c0590c3e17c422292308a130234837822521ea1424220846908f611d486e90eb2182187445dc6fb11763be445f80531e3e3fa48b44509844a43d48b18217206a142417982f122063ddc9428031030e141c860812701ce3f4c7fb844500ae22fa284c22521ea085c81a85f30a1240bc7bb4509842e40d411290f50a12017c8e0886f231e40cc0454509806a00cc86085092069458e8b19191232f1e5c87a5191a2c64a1486082ed0a1245a610b9034a0670234837816707da0d32284c5f100be404c2849032a2c70bb419f9103042e40d418985fd205d40ce8b690dca05f017c81a822521ea14249855013805a111480981e28a131104234847521ba4304921802d0a122432816c2bf23de194280ec23120691ade8c186b6a027460c4869242a01b244c328500b918220b40f15007847243d2802c1a112f9400e2f890c0a00313b40934fff85e247047fed19b06993fee028828d0c3e4bea7fcc6e51fdd3fde8f890dc9feb12ac8754ff3a1d6430430287629fe300cc1414feb8bfe07848aa84149fcf1bec875412f825e206a530c2b512bd208e4218822811b02347f549ed83c640d2046c233213a02345308f77046e08a487a90350c3e47042f9892c811b023478f805114c23ddc7f390eb046642744f690c1005608a481a85ff05e2078c43486d1046e43d430f9353088a07f47e990dd052e24dc31b90fe93db27b4114903493db29847bb844104664274942910305ea023478f8051005217f40f188690da227b4783cf0726a601747e94fefa49e43fa52cca5921b93f9e2208237046643d484e8449089e437486080611e0d298653090dd00c211a49854f0b91524302530c187006208748268f0b261608cc02e82370452427419c8fd321ea40d447f85f310ee460c5308449088a43ac86093670a0a440c21082f30956078c0128ef894c30c6c5304f0b88ea430423e90f5011a3c7c0298441117d3c0e10f90f48a13460c0f1445f80c24c22046c05b046e087411990f5209a42747f7845f21823c2c046844f088a43ac86e930b1eee10e4741850f021f494c7e9408d9e16117c8608229206a08dc87a810f1df200942f98fef0466427410e808d1e06142401890eb0dae3ddc8e08871230a104c79ec48b09b53c2e22f90c10882021c046445f845240d411b90f50be63fbc119909d043a413402d8f0b0882022422f90dd1e7a016443f890b06363ba47e9801510b13c2e119909d046e43d402d821d209a3c1e01a8f0690ab2154437408d811a27b611b90f4811b3c2c0878ef9004e061c0c581831eee42747e980e3043a413419c805526a621dc410808d1fce27b27f7c61f1fd708748264f0b80b6022c11b821d21ea41340878f0b0c3e3be400a8f3d121a242c8ad8ee91f16437423290ea9fcf016c23d846921d643747c58ee911713c2e0878ef9043a413430f8f0b21d63e2c8ad890d1e793d0628381269e17043c77c821d046608a481a80250be6413484e805b1e16119404490dd00b23f9c09c88591fa53c2e2f9861f01163c2c7bb892d2381) (ReplayFast.packedGroup 6 0x13b428289372206007c7bb8fd305ee05ac07181038206078a8b3c91324d601ea1fcc48b082504fe08790f5027e40d42f990ff0c320fe48b39291a4d64a921fcc3f921ba023476a804900963f4c82692398a464a428b3d2390657023403b8ed4827f48e40468ed5027e3c7c0238077027e3c7c87f810f21ea1864419926b264e2474489906f0dca192c2e8832a827f4cf47bb803924720fe486e810f21ea023476a809100ce005c070921703664d2c8b3807910661b4442b93030a1e054c09f8fd2a2cf023476a804900963f4c826815322cd4d2e04681751da94d169358913235d4cf60468ed500720fe486e933d1e3e019c048801701ce3f4c024923900ee20cc42b86d101c2043c87a921701b24c0c0d9828b0a1e04fc9868173209a085484e530380ce036421f828b0c7e4c0a99ec03924724d1499e906ea68b023476a804721fe043c87a86190dca0a4403b883724d647b448982bf260e192c12a90c10bde48fc1859102a67b023476a8047247201dc993c08d1daa011c08790f521fe20cc3688213209a497e14b930ca4730fe486e810f21ea43fc0468ed500020064001801f0042007481a90c11eee184c97190eb0dc648e478f93270426413414b80cd24be4c32993d0ff021e43d487586e30e4a4c8e22d8a0ea473184c971809100ce48e41398725144148e691c80b8a5c7116481743f9811a3b5402690ff021e43d430c92e3003200ec01c8037218240d47bb85f107f248ca984c16b00f10fe60468ed5009a0fe4935934487f3043c87a90ff0dc24414372906f0dae17c443e887122d246b484e825507f20b6410d828b26074c3482652e3a1fe023476a804d021e43d430c92e308614bf628291bca5c74b8c875808d1daa0134466883d00ee023476a801f004240d486092e98c2611b481752e3811a3b5402690ff021e43d430c86e3245e4b8c21885eb0be217bc00e88c72182440c7bb88ad0a1613342458426a5c7023476a90ff021e43d496fc619241d4ad611391ef213948be30c86e324651ace302846f205d043e087906f21fe023476a86b321ba0134917847d088e3be4860801b11523ddc94688351066460c368881f209a086481a82592066077c2fe82f125c54a364548f77011a3b5477c801b24a305d4039522fa1fe1acc86e810f20de48bc776904ca45f43fc35990dd0c46023476a8219206a007c9075189807e4d9a817c03b0ec51e7e010920e8ab3126c46b85588d67023476a86b300924072359d0ff021e41bc0468ed50f3e3ddc00e902f00e620cc368881f209a20d48c186b3231243048b2808d1daa00742ff81e322d20bdc971518980ce46223cfc6b3232243ac033808d1daa48bc3cf802123124302917c08d1daa1144785479f821e41bc87f86b3232243ac033808d1daa01dc41a8833106e456c36891ed103e41349178ef9012200dc3cf801701ce3f4a917d17d08ba43049739165843240d23cfc12d21fe043c837881f209a1acc0338631012200dc3cf8211002e0b9411183372476037a41fc50f087d207e312928c8f3f043c83790ff0d66464487586eb05160b041f683f3213a1e7c88246b3821e41bc87f808d1daa3c7c359909d103e1b4452c82232099207e359909d22ca023476a810f20de011c87f8833107e01dc039922f1df2023c40f8f77205e43743118223109e413240fd22f1df211040468ed524a24304223881f21b949468b28605007e08bc211903509160964054522f88fa43740468ed5103f4bac40f5165811a3b5400f822f20691ace0468ed50d66401e010801d21821ae64548f768d67401c77c808d1daa043c83790ff0522011c42a88351066460c36891cb123a2964826916521ba1acc35c86e90432441481a87910d76440a8b2c47d0eb5296631289068d770bcc97446b3821e41bc87f8291011a3b540238855106620dc8f692b508ce1b4435992b114b2413235cc6b90baa1aea803c08d1daa043c83790ff0522011c00d808f200e21560468ed500ee01cc0b981791fa63ddc97588a921ba111c860410fa1fe21549178ef9045608d410f9035213a41343129251021e3c7c047916494cb01ac8be410f8882023476a8a6521ba019c89f91910a1e43ac22890c111524bac0878f7694cb11040468ed50036215422390c10c0a22a47bb82f102f201cc41a883323061b440f181fd1fde17f41458fd32206018c2818a650849494687f821f209a023476a922f1df2006c42a925121d6477c78f919125be437297bc5ff08254b7e87f862523c302348f08ed4a32318c48c851df8c4a006c8ef5251a1fe087c8268625045640d40468ed5245e3be400d92df23c64a6492852e98bfa078a96fc441011a3b549178ef90036215487f8077106a456c97392df21814b9e2ff933aa5c7440c3cc909ca5bf117486e92ad8c464a6600d920ea4c71214339526185be0cda928d0dd1e3e18c418b5231a3360d2242ac08d1daa012c10f904c82072154081522f846a42748f790ff043e4134312808d1daa012c1159035046a427491781fd1fde0a2c14b8fd323e23c7a917c08d1daa007c99a447d811a3b5423e8447007643028f8c063245546568ca81dea3df02340bd8ed4a3cf0a2c95651e38c4a012c8efc297237f01dc8fc81fca323118c18b502f811a3b540b5901da5d63f4a803d32310653fce9b9910294b301b48be481f82de))) (q (ReplayFast.packedGroup 6 0x407680e90dca64f3fcc87a808d1daa3ddc00e81a7209a219484e8f1f008e05e403988330da220d48c19197051607f4933c1f906363f4c31592eb21b9465e16c822b04aa078481a4ff3811a3b547bb801d034e4134432909d1e3e011c0bc807324d6244c30f84550c9921964328f769f0b11b47c248658f4643d435c906f034e413430f808d1daa007478f804710ca01dc7f3d26b122619342f9822720693c0e309932693db148c21f4865811a3b5400e8047021e110422a844d21d6437431b8937086e3f4c28780e302d601cc419885724cd1ae60d3904d011a3b5400e8f1f008e043c987887d24d601cc03b816b08aa11347e990eb21ba18dc49b42a39e1243720ecc5fd05ee01cc43581e2834f069c87a8fe70d72069c87a808d1daa3c7c781906f008e3fcc81a801f10aa20d441b918310ca1aec88182a31fa605cc4f682ed05e23ddc28381d902490a8e0468ed502f60a8a780c5ff1e010a8e7f990351e3e043c31c8f0320de069c87a89ed05e23ddc0738069011a3b5400f804710aa20d48c186bb220620e48c786b90f22441496e8319042245ac0b082a322cb16e488d4ff3834e086487a46b9834e43d478f8f0320de059c7f990c1044642748b289ed05e21ae27f9c1a721ea023476a8f1f008e3fcc8818fe7011a3b540108855106a460c35d916483b3067c0da83ed03b13fce0d391969fcf088c84e47338e660baa4f6c08d1daa007c0238073106a460c35d91031072463c3c8910507de0d32268c4d122d240d2268c5eb0c2618447f990c0834f043c31c84d121ba01b49b9808d1daa3f9c8608021021e18e426890dd00da4cbc2f88f1f008e3c0c8378077106a456c209848b082a13b48c1936b1c8a390487586fb09263be421f843b26ee14ec28e85231fa62a0c0b589ed034e3dda4f6c08d1daa05ac0b98f77213a049410a82ed13d93f9e26890dd011a3b5478f8f0320de011c7f35379807610827f3c10f0c7201b4997808d1daa3f9c03b926b122619447fccff90df611648754fe7811a3b5400c801f003a40d47bb861310cf116c43344d1811a3b54781906f1e3e113430e937921824e1400f801b206a3be410a9381213a12ac7f384d0a70b18740468ed5089a483a9bcc61d011a3b54226879ea6eb172c26e536b811a3b5478f80470dae4dac9bc937521ba43fc81a8215213a13460468ed5008e43fc81a80410c261874226938109164e14212846d09a243aa9c2c08d1daa140c28291031eee4e0e2f7801d02f244229c0c08d1daa4dec2828f77003a483a9bad37908b64dd29bfc01b26b14df62f99032a6f7184c0208426a6f31b5c0468ed52182114c0109358a6ef02548dc537580da043c31c843aa6e7118421d536b8cbe43d29adc173201a01ea9acc077201b49ac8065329a3da0afa87fc61d089a007c338c5f31175094e33882529e073c0c08786391e3e023476a90ff26b21104226932921b94d660468ed5008e084c81a801f00ed4a960108078a1ff43fc1099034a4bf1b5c32850ff821e18e42f984bf21ba01b427f464f8aee03ac27544ff887e14e421d44bfa4d6244c0468ed5027f1134921410f897e193c7e984ff027e3be487f810f21ea18640468ed5122649ac9408f1f00c64a940468ed5027e3be427f925e8d6f17cc30c86e50d6e40ca25fd0ff09fe043c87a84bf206a17cc30c864ca503006c0238076897f13fc87f810f21ea1864940926b122612fc97890c0897f43fc08790f5097e1b8c875928124d6244c27f86190c26010423684250a063f6c88144bfa50249ac48984ff027e3be487f810f21ea18640468ed5260e192c86085eb0bde010488192990a06437425f8424a503193c7e984ff027e3be487f810f21ea18640468ed525020114952c04b009a413486e92a521d61b8c28090c126ab148c22d9370a54b18fc49b528189fe023476a813f1df2400e00d80768c9f13fc0468ed5027e3be400d8049250213fc87f810f21ea18649358913200643ac371864ea00749ac48992a5206a4d5436b9002a6ab13fc87f810f21ea186432593070bd617bc860910308da4cf6281932780821092801d26b122620d48ad84ff21fe043c87a86192006172c88286e1260e283c23690c0a007043c87a84df264e11b4801532789fe023476a813f1df2006c99e52a5811a3b5402484ff027e3be400d90ff021e43d430c85f3249643ac952864b0dae1b848829327106a456c2e5933d89ba137c245846d08264302993c4ff011a3b5409f8ef92607012400d9280a54b012492fc01b2681492e00d86190dc622ee911807689ff043c87a88bb1fa6492c81a85f309fd492e0468ed511763f4c024813f1df2110408790f508aa43ac22690dd08a6430400d8e451c82184c8c38041093e129c212851d0a0a3ddc0b58073087220cc368925e9177043c87a808d1daa1154875844d117513fe09f8ef9011a3b5400d804909fe48260b7807289ff023476a810f21ea114c860844d21ba11548758441027e3be400d8e451c8220d441991830da2078c92f924b09fe147424f843b0bba178c90444ff894e13fc20f91bd0c1e3ddc17b9102a4bf043c87a90ff00da019c92f524b811a3b5408790f5089a492c86e525fa09a497c78f451d8a3a14642bb413f821e43d40468ed5027e110422a844d08a643ac86e90c1007612ac9719187084217ac2ee860f206a) (q (ReplayFast.packedGroup 6 0x12c98681ff05ba0f241bcc299110e0de2440c61f0be61bec325470d8b661f72384c067249d1ae62778f34858305ec84e42a3a6963dda14ac0212211069e79c88328287187c32640cb852a023476a8f1f008e032c860802100ee49ac48981a702864bc487a41438f46050a0d3c143034e413430f87a321e9050e14a808d1daa3c7c02380cb2182008403b88330da2069c826814306320ce40ff8fe12271050e38481430e1a1ae488d86b90582039c14a808d1daa3c7c02380cb2182008403b88332396069c82685b902c201ac1514865851646a2386c2c10302050e84e8295011a3b5478f80470196430401080771066215c36881a7209a3f4c47f831b23f64d4c86e861721ea050c84e81a7209a3f4c18d808d1daa05cc3848f1f037628fa384d09d011a3b540d3904d0e1205ec38688651fa60c6c4b24865852a023476a8f1f008e032c860802100ee20cc8e581a7209a0a8c384870d0582039c035852302c11c360468ed5213a05ec14a8f1f008e032c860802100ee20cc36881a7209a043c18c83dd07c207fc98a861f20de43d438680dc8e13427414a808d1daa3c7c02380cb2182008403b883310ae1b440d3904d0e123f4c47f831b23f64d4c86e861721ea050e0b381b50286119c425c50f086d1c260c082c08d730b040738295011a3b5478f80470196430401080771066472c0d3904d02b6057c035850f21ba18ac2194295821e023476a80cb2182114c87a862d088e437422084370a1e4bac7e981a7209a3c7c02382951066215c0b781b502860c6c3d1909c89a304dc4104295819643040468ed5088e437422990f525d63f4c0108f1f008e4822065c2c1034e41340468ed51e3e011c71f8e4309a23be4454850521ea032c81a801f052601dc22084551fea46f2149c5f3003e187c02388351066460c36891ad03c624cc98681ff05ba0e8c14982950bea220413340cb834e4134160803f115243d430f850509a23be40468ed51e3e011c309937b10ce109424584ab21ba11048758f09118e23349078fd9109620f400180cb039a01ea268c4d121ea0b0401f86b926ce440c2f781a7209a187c0468ed51e3e023c00d8047021e141421284210bba177c309848b206a1c2441a887700ee07f44838455051641bc87587110d9d1c260468ed5003621048c180a70d76078c0cf909d05da062409246b9834e41340468ed509a243d430f8f1f08824a0441986d1008e07fc93589130e121ae484e48558bca4c42384c1a7209a187c160803f06363f4c32680e70bd617cc2f7903522060c2c28581f326f606b409446b9834e41340468ed51e3e134487a861f250220cc36889071fce41ba268c8a905833ddc0468ed510ca42740bc81a7209a007478f804705820fa438486b921d601cc41a883322b61b448ca92b120de29bc87a824110aa43047c584d11df129be0468ed5003a011c0bc80731072463c1158a6f2069465678f808d1daa011c0d3904d1eee0074432909d02f201cc09e8fd30c5644e630f90dd25d643d209ec83310ae1b4441a831b01c607e489c813c90ab023476a8f77003a219484e8f1f008e05e40398839231e20d48c1870905820fa48e0885520691ae635c906f1eee1c2416083e9011a3b54432909d02f2069c826801d1e3e011c039883924d6463c4899195206a2154860822b21ea187c8cbc45325e121560208855247d465641c918f011a3b540bc8a6f85e20d32268c8352306456c0468ed5003a29bc2f5860709a2114c87a4a6f807220e48c783e9011a3b540bc81f310ab0bb41a643f787ee0e62384c25505820fa47bb808d1daa219484e8179034e413400e8f1f008e01cc41b91ed0e1241bc14682bc8e130b44160cf77011a3b54432909d02f2069c826801d1e3e011c16085cf0e1243ac0398835106649ac8c186d112264ac40fe906f051629bc16c825510aa3fcc81a4a6f821e023476a86d70e1a43d422a865090ab023476a8f77003a069c8268865213a3c7c023817900e620cc8e58835108209541398ef9011e02a424584932182461c2208f0908b64372384c2c10b9e3ddc0468ed510ca42740bc81a7209a007478f80470e121ae4837885500f2448441a828b1082460c16c82551fe640d41398ef9011e29ba7f9c2f103bd215635c906f1eee1c24160808d1daa219484e801d1e3e465c87a8855106a20cc11591830da240d47f982f1051646528cbc4410bd617c42f985ef218240d499e910285833ddc0468ed510ca42740bc801d1e3e011c03981a7209a0b0487a861f1eee023476a8865213a05e400e8f1f008e20cc93586d112264d4c7e99197221243728cbc10f0c6e01ac997864c85830b0487586b920de3ddc384808d1daa219484e801d1e3e215441a883323061b448cb828b1fe521560468ed5008e21527f9c1a7209a023476a8f1f008e3fcc0fe46b99eee023476a8865213a05e40d3904d003a3c7c023828d0d7201cc87a88330da24ac47f9c1f90c560c6c86e8fd308c62992384c10f0e221c2c83786b921e90b067bb808d1daa219484e8179034e413400e8f1f008e043c0398833106e49ac36891ed12263fcc36b82c120de1c3487a861f08aa192a160c6d7034e413478f810f261e0a3487a82c10e120fbc8824ff3811a3b547bb801d034e4134432909d1e3e011c0bc807310661b447f990f5264e41bc14692672561) (ReplayFast.packedGroup 6 0x47be1d790eb206947864068402a32b1ad43e8513985be0c4288ec5670975123642888e7091a13c2888c60b08490fd61fa91270f7544162c987c4913b22743e74895874a22543dc51038b2a443287ac3db075e1ff420090eba29a168413c915ca1bb044c1884f01875e0b1c78050c185aa42fe40a9034a13b0dcc837c2d10805413635a86fe9c7f178471f503586e6100a44fc887113d407634e915ca03320542005007929623642e14ff986e23cda7fac7e312b13f4e1ed880308011bfe37f87d09eff18d47bf4f9387aa0d6c1fd4f7787aa0d6c1ff4f418c7610da44ac89505f1047e08f910c95b71a0456d4f3586ce100a78fc7530f893c2e3a887c49e030f5c2004ef98b2a4aaa772c75d0f9d3b5616e85f49d1323c44ab4e6f891215da722c03f24e138fe2f386a4969b0f541a7911090df080415444fd8b2a455a23ecb4d17d2028c568446b8b2a06ba195c32b08d6016402b8e6e88d70cac74480551ce90cae024804b009a3e4a180c5ff20650b06235901884bf1aec17992308473180c30290be834f011c039417f82f245a4087c86b00f5032e0738181006e3d02046c10f019608e4180870921ba069c315904d043e088c837817f0119069e4378f1f021e032c180870921ba097c8f0408d8196023476a825f10de3c7c78581a71fa606e4837826f1df202440ee810f0476019489c41b9821e032c180870921ba08e410f82350582413484e88330da223fa0bfc10f01960c0438490dd065620cc3688e3f106a460c8ad847d1eee039c0318f0b10de069c0ee8f1f04be08e40468ed51c8a3904159826f1df2024401b80df037213f48608f0102fe052427f823a89fb00dc3028ee509f93c2e23e8f77034e0c042ff85fd21824624881432b90de0caa160c86f1e3e08e411a82c1213921be23e8f77021e032c180870921ba08e40468ed5088e3c2a195cf1f04be0caa23ec1a71e3e08e40468ed50f3a1e8c3cb9105213a440c17881790d7621bc8c783f10699069e08780cb06021c2486e825f0472023476a9035045e08ac84e906f1e6a3ddc0bc81a708fa111c860928d10721e743cb918f220a440c1f782f50699069e11c9035021e032c180870921ba08648268f1f04be069c1954f35821e032c180870921ba08e410c904d0c5608bc84e8f1f04be023476a8f352182111c19588330da2472c7f088ff08660c647e9850f00c63f9e073818102c13cd645482389e3f08e404690071da93c16031911c89fb13f42124e4381ce463271fc25f0196043c14582a5209a1f5e31581fc8603198c11c42c184be023476a91ef00f109be8f9903284bf08e40468ed50092013480e42398196043c0468ed504720114024804b009a3f4c82690dd0c720a944478301087d08e612f90dd21ea043c31b80cb00ce4cbc0468ed504de3ddc00e8ff524d6244c3848651058208e481a825f21ba43d408786370196019c997808d1daa09bc7bb801d1fea20cc368843f044e084c84e904d26a63c7a137c25f21ba043c31b80cb00ce4cbc0468ed51c7e3be400d826f24d63fd2137d0f504de43042f8825f21ba043c31b80cb00ce4cbc3848239206a244c328864d0c3e413410982c1858241ba137c08d1daa097c86e8e3f1df2006c1378239206a00f487a810f0c6e032c033932f0e123914720845921d601dc419926b0da2244c32886d71ff21bdc8379105053e089c10986cf0fae4274826866f26a613f47e9937b1812167c25d4e3f821e032c3848e3f08b6430271fc239206a00f406580670122005c0738fd3021e3c1483790f50c6e4cbc384808d1daa00847f3926b12261944160c6fb1e690a9e07482ea84df097c86e810f0c6e032c033843f0a761c2212fd0f5011a3b5430e844d05820064010801d003643047bb8ef904be09bc0c482a684bf43d430e808d1daa113416080190042430400e8f7700363be471f84331216244c368926b04be01ea153c239206a184c0468ed521ea113430e826f0a0a0c0c1534e3f847240d4309808d1daa43d4226861d119a232c41e891304de0c0c71f8505054f0a9c9bd4e3f811a3b540b3807a84df08e481a861321ea032c087808d1c8a39047ed91030616142c0f9937b04e60a9c121806504dd0a9e0f980b7024909be0488613002e03a408481f304f609bc1cc82a701b113fe032866c858343d430e808d1daa11348f042a380c64c6c0b2425f8a1e08e481a808d1daa097c27f8fd30546085416042a3847240d404692b5209a090c7f08319258e0a8a27fc08d1daa05cc09a909d1fc20854826425f81960194031904d1fa604d47f04239a1ea032c062810f0d62023476a8e3f1c86077400f84ff21ba0134226825f00ca413411f82b3097e08e403c44bf8be6007c41a883323061b448d681e3261a0e8c1238a3e8473032c03182391fa5097e0468ed521ea13fc86e844d0c3a013406591951df2482425f904d04be21a443886d1239649ac7f0843300f6143c0b381351df63f4a25fc08d1daa0134226920920de086c84e93650be612fa904c01f23e64df28cac08d03ba032c08780911e0a08fc89cc2a501b13fd60658067021e18dc21f8f1f1fcf023476a8fd9809201da79ac46121d53c7e2918fd289ff032c08780670c6e13fa12fd0f5011a3b5400f91ad04ae097c2f981e3021e032c06286b11c7e390c0258a3f14df4cfc43e4a3f8c3e))))) (q (q (q (ReplayFast.packedGroup 6 0xf40f5822f0f2e4fca9fac197154203fc07c8b450a8e29329f9c5630aea12f41c081970ae21f2428693f3165a2a845a48b450e8203fc67a53f3892e4f8c6d68de719ba1c2c17a8b33966619ec59a53f180e24fbe3d1823a8ecf104c3b38076a7b313bc5a24d39818e086469c91e5833a066479ec2a501bd34e669c80c704ba4f7400c8ca123ca023c38593d9106a210405484971a7a11bc79e53d9808e006403b93d9034d34e610c82231a713f7e24b8fdea3cb0e041c982850aea158c25d8081164f12544dd491b89de0bdc5974909a306223240ec4971375031e1c98389018e1cae8a782ae8cb30c9c92d414f833606640b3817902d634e4681832702b5031e9ee838107260a1448d93db018e1b7c593872b184e053c8f28d30829f246c593872b0cb2309c1c08393050a4f7406386df27b6006440e82111212088c69c814f106e47b41f682c2829f00642ba856b0ac615c40a78077009a01249ae92eb1a05053e9ed80190aea15ac2b1857108824f640d3807319420134024935d1a0646449b8814f0976020424a8a4ca7b305e40b98ccf1a0600fc9758d3d088e3502484c0190dbe309c40e82451a920c9c6818049121201dc039845302d634f401f8cce921318642f686df0aea15ac2b18571106e49ac8f6891322ce192c6508441089a0c5c9ae481d8c2e18fc3198d411a9201342f6844d11751cae32c838107260a149ee891b018e4f6c36f8f3f10da24648f69167121206740cc93d927b64f7401f819d0332037c1c08393050a065c8028c988cb32c9c1c08393050a4f7448d80c727b6158c2b585750ae224f400c8c67182e17e40f088690da21964635804b103d196633386df18ce17e400c81e123062434434885707020e3c9f78c810c66088c63993f1103a1cac2f486030cb2323418782f316654fc631086231922469c63c53ef8c32192c2208453089a31d463c803f26aa4dc44478c5f18c6143c18c93ed809205ac9774b2787020e4c14293dd1236031c9ed8b2718ce17e436f801903c221b48f693e922ce316a593c5630aea4f7401a84bd07020e4c142891b018e1b7c9ed819d03322c9c79f886d123247b4484916727b30354656516785220afa593c035033a066469e8497164e0a4406a8ca0818f4f6c6a885f91912006479f886d10e2210c9359185018e00d401f8c4b19e215d42b585630ae206740cc8175034e248606f918a818f322400c8575032e158c0cc84bd1bc6125c5938aa115be104c20b80c7189600c40428cf101f62932063c5750ad6158c2b8844708a2114c0548dff1c2e38a406391912315246e9ee838107260a142ba819b032e158c0ce918d007a12f448d8de3191233c424b825d03422a8248dc5630aea06740cd918d097a4f741c08393050a1b7c01e8033033a066c8c6801903d6248412e891b186e33748b38d6323cb0a3c312804b057e47940fe5167833a066c8c68215043236b46ed81790c324f648b38c0ca7b30e241c78441089a11546e98dd7111e4dc431f89370a420cda48dc25d032e125c2fb8909164e2a84596891b051e4614209841701fe334c60f821908a633a2490c6df0cce00cc0ce819b231a31d460b85f7124231ac10c8c810c324f62490c28f0c4a012c49081fca7b74fb49ed8c84a7db096412e8d4ca7d74fac148828d1aed4fae2ba856b0ac615c4651828f23154fa60ce819901bd4f9e06f8ca6a7cb358c1468caca7c74f8c24a849118e94f8e63e84971bad1e463c887dca7c3013430e85f1252201da9efd183121a19229eec19b033a005a9edc25b18cd4f660ce819b231a31d400c8033007a305c62f84530c96244c93593d702f2085463953d7833a06640d380d718b54f56100835d04851a3634686970bd14f4e40483bf0b424edc8ae8749278d4f463d8866f0aed4f3e8a6803727454f360ea81d712b5055e0a98157002d4f2e104823ea7930c2c9d753c78d2a1a2c2f4415987be16e40ac81bea78b0f7c0a481ba829716e40a581bca78716e40a581bea7830f7c0aa81baa77f183c8c48425219302cc0d850ad930a07244cf4ebba15a3aec22390c880fb1c1403e53bd8886114474853bb88a2113c76753b9a16a3aac22a90baa3b316143a087bd23b24ed2335c66b09114ede1df87c4a76b138c27a53278b424c9a9d1c5a127454ece2d083bf10121f129d8c5a1077e20248ae53af8c2207ca9d2c5a127490ac63b885b70fb90ab6158838705594e461db93908aab15f48038554a75b080419c53a98d8a4ea29d5c5b310024ea61f287dea74f165489253a582264e8e1df910ca7430efc8a684ad08094e7e1b78f3785ae3cda9cec373273720341ff492387ae248a9b3c37326cd4cfe1d9915c90c70f5c99f43d38b5e0f4c3ae8862a7330eb41b283fea72f22949b88334a56b4ad44a3539587a616bc3e8539387b61ff41ff5391822606a29c7c67b271b131c37f538b8b121eea9c4c73509d54e1e193806922d54e1615b904ca7030eb41ff486382761f4c43181b6a6ef0d9c1ff536b8ee61f722abc8151eed126e24d85570b854d9e1d883fea6a7203c16b8402a697184430687c8a67f0b2c200533d848e0adc1335327877e457298dc5890aa94c561df8114a623202c78f52b591ce13d2946c20d246d1a3e34c868f0bd11f3e1e387ce86b30f541ac4f35902a3cd2933c3a50e821ee2918ce890a2d) (q (ReplayFast.packedGroup 6 0x210c9358a4d1b2a043c6c8849508aa02a40038076821f365469a8f3f10e249ac617810f12363634026844d00ed246e49b891a821f365469a8f3f230624342fc8c2f0c2e043c2268d8d1e7a3674599c6d90c91043e69a8c2f03360664087816702d64f2c0ad8d0a949b0104637803f07020e4c1428d351b32098466b83810ac60e3c3cb879d0f92368418a8da905ee1ed459a491b903a342a435c86b00e5043e0878f3e8f3302946378d9927ba17dc24b879904c234d40198c2f0032246c20988b911821b4441e803d19ae00cc617819b033201ec0b3816b02f2342c6c2925b02ba085418c85231aba3f846c6491b8882114c2238b331b291e662b18575080e12f40528c6f1b32125c9ee838107260a143cc8033007a30bc66b891b1b0a05e45268b3b03d62cb259dccd7032e2a849fa80ff16822d1422984470a66365489f8d8c9237246c66b8305165a08bc9fa8d9508a62d0248dccd7080e158c2b88da10a1a4f623ccc5630aea101c25e80a518de366424b93dd00320e041c982851a6a1e640218b3b12360c1c3e48da116921ed43d08da8967730bc69a84970bee3cfc4388245230a104c2208447166745f46c6491b8312125c2fb8197024a13b420b88c1105a3cfa3ccc197154200c40d08cd6814b4f741c08393050a02946428799188e00cc9ed891a964f124c4dd491b80622ccc6764799a29e02949ee87991bbe006464285630aea12f448d8d4d007a2c9c71284530be232f49408835106649ac8ad86d112263e2c9878e131ae62cec32586d70df24dd47234b3b8c3618747208dfb0a4211849b84b279bbe2c9c220844722fa37ea593cddf19da2c9c41a915b0d721e5c71d4b27903a01dc690804d25d637ea48dc30110e249ac5938e25123637ec026844700ed2c9e180887124d6114c94080770d6e32f40258e3727d20a946b9491b860221c48c2926b26624a049738cbd2322384a3ccc019008200d401f93db1a9a311c6768799103a348448d8e25235a21a43688b2700f601cc226804b1bf64d546b94b27833606640b3817924b605746de83190a460c9c6fd8fe11ae5246e00c881d1a424bac6fd804d24a12076024816b00e51e666428835230607849be8ff30bfa38946de87991c75031e04780a8814b0e041c9828527ba031c052891b04ba15d42b1881d167612ec5938c3e967702941c08393050a4f74063891b04ba15d42b18b51080e125c25e819915be065c5508381071207240e38b47167633f62e5840096a30e041c9828527ba031c052881d123630dc01f8c1f04ba2cce0cb9004903b246c12e8197006a00c440e900519b920762b18575006a12f412e881c9237006460b8035006600c463a93db18ce2ccc640879718be319c63a83810ac60e3c2b88c8d062a143448d4b338bee1bc48d68871230646144868fdd18fa11ec9278c79088a187432540a5818e4f7400c80a516a231e431b8cfd19021bc42f68d391666460c21d890d0882194269cc6f10c6e00640cd819d231a34e479ec63726e534e663a84530bda31f47ee915b121a192c30d843f0a42324267ec0c7014a2d4463c863725752d4605280c727ba00641c08393050a158c45d8c8119fa111c2258c7518fa010438593db0f2e1e743e48c8d16a2325267ec019117632040268077106a456c8c18cfd18ce17e45994cfd8032066c0ce918d007a31d462f86b90f2e3232599d3db03c2319a052c0c727ba00641c08393050a2ccc67e8d39014a22ec70dd14f197122ee02686f10bda113430e88ba814b013412e8019011e386c79e8ddb008200fc6a48ce91e7e21a443688711036210c93580a501ea01ca79ec4471fbd386e37885ed089a187491192809a73006469c825d1bee1bc470d883510ee223415f828b1e7a00fc67093e919624c3c0d38d6702d605e431c82111a2a4f8e1938db09e7b15d42b184bd103a374a70dc5ed0aea066c2b585630ae206748ad91831e7e4d748c68dd31b8b125c22984129a7315d42b186370876110422c84bd1a72453c12e881d195934e67ef8ddb0de240349404cfd966609749ee801907020e4c14285750ac612ec67e849527c6383c02086f101024df4434886d10e247b493582bf05164fa465a80471b8a069a67ec5750ac612ec12e838107260a144dd4cf5888211543848df69667097406393dd00320e041c982850aea065c2b1838f1a7207742fc903310d221c49358797166612ec67a804d04de01cc223844b1bae386c01f831519ca0bdc54f8b2d014203d440d4cf58aea158c25d85f9206621c4935886d108621a412e801907020e4c1428cf5088233f40398dc58032065c4dd897d092a4f8c050803f103603d46724cfd800e011c054849527e533d62fc903310e249ac436884304ba09bc9408007015212549f18cb51be611743844b339a7217e4819887124d6031c9ee8019033a06648bf8b3304de4a04026804b167b32c479e8d6696671c2c1c087970bf240cc438926b04ba00641c98285167a013422380731666379c01f8cf50f4605e46e24b338e16158c1c087c916a21e8c2b183810f9207742ba838f061e4fdc0bc82f316662cb425e803f0f3a33f29fbc79d1b992d4637987b516a12cf61c0825d07260a141c4879d0f46382c1fe8b3d1b614fce65a87091be52cf637983ef167934e6063825d27ba0e041c982850336067469c93f1231a) (ReplayFast.packedGroup 6 0x354404093f38c32140469e93e788b628329ecc09f10354f2e5b180a50086191c92f93d70dae340e9ba819b033a463400b803d1c9a378c66e91af00362434489915b24d601ec40e81670c42340a726c01b1c9a2434489915b24d64f2c7c5807b103a059c3108d189c9b4d3c98386170c36391c72653d78dae40349c353cb833606748c68017007a33947c58cdc9a07066c0ce8d031a3246347c58d10a70f006c03d928100ee059c02580490c42341c8f28c9ca6eb09649be920910da21c4023804923da49ac15f807b0516059c31093e91939497e36b92bb2606319c00f934524d6244c92f5345a7ae01dc0b3804926714c0e95d819b033a18348c6801718ea006401e8c5f26064f5c40e8167267318846315303906a49ac8ad89130d724d3c9838c8d1912186c30f8669192231ac39791fea577066c0ce8c7924a21874026918d18ea0084802d341260d2d8e3238b63014a1c1436b80430aea15ac2b18571200a494495d935d0d6e37fa95dc01b0dae013487f8077268a3542928cc6718f243fe02690fea00b02943828043033606748c6900518ea322463c8021269e01349a05005833a066c8c686d7200a378c6ff861d1a7140160ce819b231a1b5c0cc86191a72374c46280d7195934e600d85f1260e2434489915b24d6105403d807709da059c026891b02ea33825b1c0a50e0a22f68a7846100860e4c1c08389071e0abc4e693eb0c7e08449b889370a420cdc10a835704fe27ec15a89b88c8f010c05283930ad60e243238c4b200a494445e914f08c21c5c60d82af18ae1f7c1488b630f9a24e462948bd8c8e312c02186e51a7230dc60b8c3f1f16124c45e5251a00a191c62580430dca34e461b8c170aea158c9118c3f096e124c50a522388c22832802c043182e191c6258c3b118a306c69c8c37200a312a8c8c0592021401630c8643033606740cc934f1216472c218842d00ae143c611815d02ca4f5406f48c5811e2382323c0a5200a34e461b8c170086231461f86fb0c8d231638186690c8606740cc8f3d187618748c88c53118a488c06f92cb183618e402992730866308c287810ea447488c02c805318560a9460d52238336066493984331846143c0ae93d502c9231601385f1118a232c8ad91831226104c9be934d0916309c627860d267146463818635242940160528669182e34e461b80270be2010c1c0856318ae1be48028c3f1e7a1c1461d861d260e2434485915b23061b44209937d0916309c30686a50f8a1e0430e856b07121f7436580dd0c720a2c615805903f945c63ee86caa00b1be4323c5f11f16456c48686470c2e186c30e8c531876391e290843e9a73305c021819b033a4634613937d0d6e460c625890d033a066c8c68c270be6194492186fb187630fc22c924e97231be43284b8f895201f25a4cc911aae482435b804b008e39346bf91e5198929de02684329237066c0cb803d02451e6633491fe8bb736246c8810b8c162932021c5db1b2a4f745a88043003231bc05283930702158c085844114ee30bc2298455089a36246c88d8d008200fc254827f1a6a335c20f85030f32078c438926b1236178c35686a90e2e1f1253bc0350062362466b84451b1a06848a78ca7010a065c0cc86211a1605a40da8a328c43066c0cc852302b9042e2ed8d9527ba2d4400c8c6f0aea065c2b1810b006a00cc0188b411b1234d466b8d91096e3e2c24988c1105a078c8e08d850316188407c8087159118860438a768217176c6ca93dd16a200646378c2f021601dc3108b491b092d462f885f31b12010469a4b4996921e3c6d24b49a4d6244c5a3c61b0c9918869358913106a460c8ad86211b1217c47c58d910c9a186430e8d9d1e7a3632310c041007e34d48e08cd68217066c0cc804d009601246c68d5d1a1618fc9aa89370a4605941988d891b223694249917080874f7400c85db1b2a31bc052819d033217ac305860d0c12362469a8da1168e30bc0218453169213b40858415118220f441686bb1b0a01dc02580490c412d266ca8c2f08a630bc69a81970332091411f8189270e049468582ed03c621c49359302968f368469a8d890702158c1c785710062335c286831509de0bdc4f14b4188f6283259dc60b08da293625484228f3314142818cd705ee36822edc19b033a176c00b47918f2e1e62332c7690f221ce2317c5e30d59188668593871ab9176e3178d8918de0e4c1c485db0c5a18cc3188d9d1aba0aac6c68621185e00c4526462180b206740cc844723be4f9a2edc62f1b120064052838f0ae22d0401e8d350bfe2cec6ce87970f161e8c92b8da11b4a3614332872d0c421aec41685da9683029459d8b40968b079c3544b418c5e29366ce8cd71b120e042b583890ac60e3c2b887970f3a1e2c3d18da10a1a36a43ef8da51b0a0c4427787cd05ea2e3a317c0a507260e040208035007e09fc3178a4d1b222cec32f8d9d19ae34d41c0856b07120e3c3cb8da1062a1e743c582f71b521f7c6d286e70f9a2e4259dc38f0ae22cd63349256949b0e042b1871509521e5c35587998f3a1f12317ccd7185e066430b86330c6218bc6ae8d8d1b4a012c9908d0b021e143c11d818524b60c647f0887d119610d2087c19b07120e3c0cc815d02ca061419a40a5a7ba02946cc8c6f0f3236240208d3504c200fc66b8035185e006479f886d10e2))) (q (ReplayFast.packedGroup 6 0x45de6ed918d047d40f66358d771ace23146514e459b62111c6d6472b87020e4c3958e0b84fe066c0ce91749b9b0aac9f4474d8036008463a472b80fa0e4c1c4872b0e9934e61f683f31b991d363a683810712487a3a6c0a50e2a010c15cc74d057226dc15b8a0485730ad415c89c08e9b26c44ea82bb1395043e311920e80fb02943348705021e1d3403e47918702158c3c84d25803e006c633474d8c021a9c31683810ad60e242b186cb0ff21f143bf87dc80fb02940878b8f009e010c6408c431bb6006c03e8d49060217fc438926b025e09bc940804b197247946b7412f8882111c9278df680fb310c334812f00fa185c31b8639207a35bc03b8833229e0a9203ec6690e0a1d3403e804723ca32e203ec60d00fa122c33487050d4e2e3c6ed856b071201dc41a915b082617ec71687bf0d9634943ee491b807a4f22152c6d1120e32e2087c0a5009e010c1c9838104fe0a9448d8c8104aa19a4097801b033a066c8c68ddb0c1a3cf46fb804d1a72185c9ee86350c7200f47188d6f19d24c8403b8d1d1066043c8e5850f14ed34e679e8df700361c143348d391c62189c026819b033201dc4198837239647b4367927314ee0a2c68e850f057a05740c283ed1b7134e679e8df7009a006c38286691a4b0e042b187870f0238b43e285fb0d4a122c3b3491b8f16029438286690ad60e2448d879d0fb92d16313920e923718b4365474d87260e240ce81990d9e035c15442a5809e02943348381072609fc0978c430cc62832097c19d033646341c785710882493c152812f18850a961c78571054a111c0978df6854b0e3c2b88ddb025f18b492b404f814a0e4c0cd8381033a0a94027812f0e9a463413f8b8e8e9b110492786b708a6113472346b79876111461b412f814a013c33482a50882010c1c9819b07020e3c2b8819d117a182c8c6827f025e305c6138c3f04b200949be844910da30ec42186370e124c1460d8521018e122c2f4841f0d5a1d3439c412f87020e4c0ce819b054a22f48c6827f009e1104021819908aa113463e9279010237cc12c937d0e124c144348871196a148c9358997011e011c68c812f034d013e152819b033a013c35b918d117b22f422984551bad22f661f844f186d1ade02782a5008606740cc86b7182e312c61386e504b24df443691ed22ce0afc9578c1a8d6f066c0ce845308aa11346eb8c7d24f2385c0408df30dca09649be886d10e247b493582bf051e35ac9aa80171a3200fc40e8ce4809f0a942208043014a013c35b8453089a22f46338c7518f2007c30584a91c8a107c3238c5f0a06316c646804703b2059c0b59338917b19b432192508cdb15d42b585630ae24d743368dfe8d6f013c0218c171896309c336c6e50c3217cc9ef937c809f0a942208043033606748c6866d182e312c61b86e50c32111461d8647183606740cd8017007a307c047918d186e009c2f88e831846013c07192d90c9119b60ce819b231a1104229844d18ea374c00d8017007a33743238cad011e011c7418d11103a038c8dd464787260e240ce819901be45dc18b42a58086191c35b866d168a006c15288bd200a246a45ec2a5117a1ada5c8ccbf19e2349449980e302d635dc0a0831904212d8e0238049126e327248dc01b033a066c8c681991bfe374c9a785f1121a244c8ad926b082a01ec03b84ed02ce012c024891b1ace3454670815b02f24f8a152c6b7033a066c336918d1722391c3238043168a006c0528b631a723cf415286391ace012c8a78077196220cc3688932854b17c433486cf242a381c30d929100364a0403b8cb100960a946b34d39833a066c8c68e470be219a400d860d1e7a382c37c8d390c2e187c3678d6705160a946589281106a20dc8ad91ed08260afc24592c29c8f3cf46e94b918c8e010c35b866d168a006c0ce819b231a013403b926b1226391c92185ef1bce1e4c5c88dee9c8f191c35b866d168a006c9f04b45833a066c8c68c751c8e2d146444e47808602943729302968b0084723466d8d6e010c3238b450dca19b46338c89003e391e79e900518f12e3e3058b8e8cdb010c35b86470036488c336861d009a482403b926b1226283423692f11a792d1635b80430c8e190c0528b450036391c336846124a345b411f4e478c3a013487f807724d6244c32593070bd617bc69e8d5308da12a45a4c503083d2d169288f3d11791ade0218647014a1adc63e86fb25764c0c63385f3003e4d1493589130c96185c30d8e4716911ade321819b033a1adc8c68b451a0711fc5064b458aea158c0ce819b0d6e463425b80a50c1a2d8c00b8d030cd22d12726c28b27d1340e02186470d6e393437d8d029c9b06740cd918d1c2e375c3728e4c8d6f010c3238b7b0cda497c9be86b710e24dd493586fb270e385a92fc0430c8e2dec33680810df6497c9f98d50a4bf010c04086fb0c8e2dec3368b63270e20d48ad8f8b264634f25bdc01b20092d8e0218647014a1b5c5b1925f00364f2c5bd90050cdb190c2ba856b0ac615c49ae92090d6e012c02380491bfe359c6588d150cda0c9c1224b7b8036190c2ba819b0ac606748c684b708fe2dec6e990058c3a483a5bdc01b16f637cc30e804d20092dee0cd8197033a3e2c249850111822b2430e883d002e07ac03d803d16f603e467053cb814a010c3238b6324be1b5c9ba93d72796) (q (ReplayFast.packedGroup 6 0x3dc10c827e81ef1c0433486011c9a1a9a013c62b241d001e01380070153066c0ce8d25231a1d32003c02700ea02a463c844b008601f4003848b014a013c04f86010702158c90786170c46189c6448c910cd21c0490a812b0d4902a601380070916010c027807d00ea027c05284930152374c2258f070086013c03e8075013e001c24980a901ee009c6e9844b014a077c380841a83bf0e041c9827f0336065c0ce8ad117ca005c01e81f119ba2e2c2a880f9150503de24580a50c02010c36b86eb0dfa378c6f786690c5a1b2c3fc86a48153009c00d804300fa001c245804f00ea027c052839303360e040cb819d231a09fc98980a908fa1bac2628d511bfe013420e40a989164c4c0ce819b231a18042ba856b0ac615c407b935d1bfe0964054888d0cc2460c20f90330a06386a07bc19d0336463422580f704b2292a07bc65d1685009e003819b033a305c2498c37231a03dc6134007814a010c027807d00ea027c2ba819b0ac606740038c1703be309c8c684b7186e009c3808be90dfa1e7462b40279876110c013819d0332312c3758623118a133460d88dd11b6037c8ad891d05163e1c20941df800e03de1c0839303ba09fc60b804304b226f2055c6010155001e0528043009e01f403a809f0c0215d41c9819b070215ac2b18571033a03dc225845118f2374c454918d19c209fc9ae8259000e02a46ff80ab8cd21c043c886a6815306740cc86eb22ce0afc9578cb0800f006c44688911082460c93580a90156077c00380f900e503de021807d009e01d404f80f718f201340cd819d1242319c8c6874d18ea2b2603b883522b62b22490c04d014a180402183930702077400f827f00ee20cc41b91cb115a133464486690e021a9c7268f0918d503de021804f00fa01d404f80a50aea0e4c1c08563003624840ee872b04fe03dc25b8dd31e0f4c4c20dd2ad1bc503de07b892107020e4c0ee827f1376066c0ce841b002d386e2fe8e0288370e041c981dd04fe106c4dc4921808601f40278075013e02942ba8393070215ac2b18571124209fc9ae8a4b809a006c30092ad00ee354441986690e02472c783492181ee006c021807d014a013c03a809f0aea066c2b1819d231a12dc52582191ace012c03b88351066210436880c7103e2482525c04d0aea01f42b1819d0336463425b80f70036010c0278075013e029403b92ad106a210406389218432066c0ce853322ea4c4a299c575072615ac1c485630ae206740cc82ab1241133637584cc81ef14cc41991cb0da220d4021825904aa01f4052804f00ea027c30080f714964ab470d8d510cd21c04783c6a71c9a3c246984e4d8702158c1c785711c9a47fa70dd2ad22b6095400d85750336158c0ce918d096e4c4c6f18ac98142104a525c25904aa15d40cd8563033a35048c684b7262637fc40f88238432359a07bc04300fa013c03a80f7013d14ce021825900fa013c03a809f200603de026804b1ace08646a0409f8aea066c0cb8563033a32046218e0f1bee006c225804d0a66208c12c8d49231a12dc23f8ddb1592027c00b803d19d203dc208c83500ed03de8ad882101ee1042411cc811886383c6fb8533009a112c00d8077106a21040638e1a8a670134225801b033606742498ddb231a352420ec26f0143173c907407580fa013c02180a50726066c1c0819d01424af46408c431c1e01d4305918d04fe352412c841d0916208c0ce819b002e00fc674935508b634749b8841f02d614cc5254823891606740cd8017007e33a48c68d4907020e3c22084c326e2107c281852d1c5a0c5417b8b30883b32040ce819b231a352412c8017007e33a400c93551a3a207441a8841034202aa03ac043009e01f495e8e0f083a38a43758c43190206740cd80a1002e00646ed845109261cac6a4803d19d2208c68e804902d601d47838836904718fc4f6441d808601f402792bd1886383c640819d0336028400b8019014a15d42b1841d096e376c3958d490cd218348ff83810ac6079c35486ad0e061d243e2472b88a21caa20ec0a50cd2013c95e8c81033a066c05080170c7e010c1c983810ac6182c8c691ff04fe352412c841d0d521ab4381812b071e15c4961441d807e33a46218c810032065c245841b083a1c2465c89bf12fa011c04780c701ee208a961c7490e7129560bc82f114a94aee03b91f9103d4a4601f8ce4a4f333940bc8db4a4bf35ac2288d62a2ef012c99a881ea2db385c2288de281434af40504e4d8e921ce43c287c48e570c048aa92e6814301f40278043033606746408c431c1e35bc8bb804b0036124c2288077106a20cc8ad86d10826173c48381fd1c9a32e203ec04f008601f43958c811c52310c050916d24be35bc025881f10ee460c9ee803f007a376c1808d48a4bf066c0ce863f002e00fc01e8ddb1a920c04438926b24be32e42308646a4bf4cbc94051bb84b226c28b6c043009e1cac62180a100fa11843238c81197238a467491bb22da35ba8ddc08f008e006c40f887710423a0c0718d1c8143013c3958c430086320403e80a50726066c1c0819d1bee02847148df70c46310c00d8ddb088e483a5a4c19b032e00f4181818902410286305918d0952005c13f803f014203d62368b48814333a46a48259009a006c1c08197071e38b418a85fd05ee07648198b2d153e03d443480a11035) (ReplayFast.packedGroup 6 0x20d42f9915b2306078c97386bb23820bb46ef8e3b19da00fc28581288437086c0dccd73008e023c04e81371c6e07dc94091f9037107de26085750ac612ec220844b08aa11446fd8e251bbe181428491b1001614c498241b9811e011c6b9881b1a42006c9408835106649ac8ad9183239603244898f09051a37ec6cc81f703fe49543148e25104206e4071878d19da36f411c822b1a9908e626085750ac6027425d92e70d76377c11c803f0a1107de18d81f7064236f40dc878d1c4a089c7888d4c903735cc00d804718ce4a0441a883322b6472c7848dfb18ea1b440ff8319103531d62e7861f0c52389472088a508ba4cec6ef4c67889611546fd92eb1c49206e41991cb033606647848dfb00d6148c0b24137852e18948a140c9908e1b440fc80c9026e206a2a6c54d0a6e10da60bc4550c3e19c25f2c28d139d2d0e03393e8966b112c67a4b2783922bea526c5ed0c95037e0ce819900ca037a4d4c9a9038a263a2c6c58d07561eea4dcc13b0eba34aa490cd95089a363246ec0a900c232b42228cb0838f071c4ff486b88aa17cc9254785931626f40518a108cbb4fac4e841c7931e07540e389a88a77066c0cb929c88e34df448482be80eb112c956404f9ae634846fd8dbd1c2618ac22591fa8087001c0218c1b00ca30ac0318c23009e19741178c330636305c6178075188e09741c08393050a0e3c1c48333136901d602780070086306c03380651856018c6178393071214ec2388c4b05560a3c37480750f0a315a427d215025514ee02780070086306c0338c3b00ca30ac31580631846305c617804507120e3c29d8259184e08bc6198333063611c46158c2f07260e2462582ab051e4bec5ae83ef0e26315a29dc0070086306c0328c2b185e011415e8c4b08e302ac02742bd851e4c7c40f40ab871e15c43168b34809f001c0218c1b182e013c14580878332036a027cc1b00ca30bc621804f048501d66118c2b187615ac1c4838f0ae2314c19e852b0a260c845ad404f98360194615804500ce30ec31581fd10f247b40278c4710ee460c9be8c270c1a018c611800b032e01d412a81f306d20c0c60f81a102d2256a03acc1b00ca30ac0228067187618ac0fe887923da065c0cc82bf057a1bec37c8c3f18ae01d44bd81d50b9626a203ac1c703960dd44ad4043800e010c61d806b184630bc0368c2b051a0e240628393055201d2027c25d0de20afa021c0070332013c0348c23040e010c61f865d043226944f88c43027604c42248a1d12da14ec5064043809e30bc0438291189618e41458429182e023c003800b07260e041c780ab042a086462180430c262cec236842525420a14282831103e5010e2148c3708e21adc02140ab800e01a46118c17185e0114005857507260e042b1838f04fe309c12c8025109e307c4358c33048a22a461b87970156313c1878c47097a0bcc24b8b2c90d7066c0cb81890446048c62184ed0a0a1adc7f58c36909f009412c80e3103621a49be8ff31886088c619465d982e30bc613825907020e4c4904087800e013c101808688e330dc382870b188e310c35b8fde810f001c0278069184601d60cc81b51331013e6158007185e18ac60b808f008a213a021d2cb1fbe311a003c0070086021c9ee404387260e0470580070336067403a8007009e010c1c0819707120664238865d04b24f740188085199e06844bd895b039a072c4c78cfd130919760cd8197033a06644cb897d002e0714042895e88e3283423880a5000e013c0548393071221ac15782ab0c8e1972435c0a5000e013c05483930712453c92782a90cbb089420e4471814a001c027804307020e249f48c5b08e20a441468c8918d61c1411083fb057111c60cd8197033a06644bf8999038a005c0428960883b31d4640844518f102a6305803508e22932027c007009e02a4021839303360e040ce8221042e09fc46e8017010236d41c0838f0062339418682f1136502a62ba8563000e013c43584b700860e4c0cd8381032e0e3c0ce89b9044a088410b827f002e00c40438085061a107432e844f015233744be895f01f226ca525c449089e374a4dcc007009e21ac63a82251902113c9ee80871419248613f89bc8cbb352432e8dda91bb31f412c8080815302a463a48918ef20cda330c0fd23b1013e8a7804e813f15d42b585630ae231e412c935c809f0e4c04f804f000e010c05283890552198444893eb11b6237448e937d10e246144358f8b27c9247665c828d1add2376698828d1941236e33492b291230e241c982a913a121ae0cd819d006a005a330c38907260aa4330804290831fe43e2466198d647d462d465d84b22c9a23ec4431bb510765058987014626e20efc39307123732054c2591a79027e003807d8336067403ac033002d013e8a78d6b18fa001c021839303360e041c4819d055232d41468017006609fc8dd8080800f010c1c9838900fa001c0ef8e17009e0aac6b5828f13a1013e03e8007187e01d46f9804d0152010c63e804f013e066c0ce841d010209641118db50cba005c026847d007e111c6eb465d9b6a339493c886b1fe511f612c807704de20d42ff91831bae3fcc948441d808601f402780750432027a0efc0a50cd2010c027807d00ea027c380862d0d9e0e4c1c481df0837453c15441df814a010c027807d00ea027c07bc3930702)))) (q (q (ReplayFast.packedGroup 6 0x59c3c2c53b19d9076650680a51bbe01f4022804f1c2601b402f80691bf6311c690844d1c4a1acc45492a1190a33b471d801b02d608640ec8d4c846b1b440fe41a780364a0404780f5819220ca052ca0d00fa002c0528c4708a6111c0108e251bf61cac0358d731a4203d46a687a30f2e36f471d81730636097a090c629225d03d603e806b1a42002c3958d7300ce32f4022822b1b32029c3d18dbc814f0a340b9831b258a069a052c07d0016016c030805d197a37ec2228e25046234841c98381032e06740528c85017208dc14040a583360e040cb838f014a33b40c381230242141c3d1830e814b06d40cb8199034225ea03ec381032e0e3c03e8e25046a321405280a71bbe4f745068453188e00c4019823319da35343c28dbc814f06740cd8017046a32140ce819b231a35340128035007e311c67680f50916453c65e808f008e05d40d08073014e210c41b40f5807e33b41c98235070206740cd918d050e35346428197071e03d43078e3b062a0bdc0fbc9811366028c4ef40f5833a066c8c68d4d007e33b411a8c85009e384c1c08197071e03d471d831505ee07da38ec60f01e908d603e8e25009e384c09e8ddf27ba00bc62381f588a6283209ec03b0956486a06fcd4d19da36f40bc8073106a20cc8c186d10d76483471d87811c8101f60278e130702065c1c7917f1bf601f462380df0e3a087c11582351ae635346de813d190a07d44548ced0f0b0c3417881f783422aba0fac04f1c2615d42b184bd09b504f600f804f1c261c7435984db1bbe122c2238f8325ed037e0278e1300fa311c8bf8dfb000e1acc6ef80d5888e283203ec3930702065c0ce8231046e001c140802f0171013e0cd819d01be321403e803b002e013c0fa80d5046e389206ac04f00ba348402f8d7303ea03546fd844915d608cc6de40d580fa037c642803b009e01849ee404f81be321403e803b01aa32f40278d4d1826063c623801f008e1e143958d7303ee36f409e8077106a20cc14991830da2389435d920d1c761dfc720413d83ee36f403e80df190a00ec3c2872b1ae6311c06a8cbd008e013c6a6801f08aa319c7128d210c0a219c0b98ced027a01ca0fbcc4703ee11543d18e2483ef01f406f8c8500761e143958d73188e07d406a8cbd008e013c6a6801f1826063c03b829303ed1e166238dfb089607d40278d4d003e483c30e862b1c4a087c6b941f5809e037c64284c107260e040fa472b83360674036801683ef08d4712407d8982158c2ba84b51bbe035465e804f1a9a037c642807d243609540178c4708a2011c06dc5ff005a47cc0f040d581aa453c0328d731bf618ac02c914f00b6311c225819923ce036a06ac0df190a13040fb8d9900fa06740cc8067058a03520fbc04f01be3214260839307020acc0fac28100fb15d40cb8563033a02fc05c803b0969013e06f8c85098215d40cd8563033a00e4027918d0f09013e0fa807d1ae607dc6fd804f1a4201743958c471b323c24466883d044e01ec0bd8dbc809f01f46b980df190a0e4c1c4804f197a1e346cc82a923e91e3601c8197033a1e32027c0df190a00e40cb819d009e36643c6c2730171013e02d8c47025a01f46b981f71bf601140fa84c1009e2404720881b0f1a283240dc16f00f51e3603e8d7303ee37ec0fa878d0c5649ac48984731c4a1e0c37d864b0bde38ea3c6c0df190a00e426085750ac61e1625a921a8e5707dc6fd81f500fa35cc03192c1197907de02281f500fa35cc06f8c85007213042ba81970ac60674030806700d6311c65e8d2103ee377c25a8021018209cc6cc828d1dfa01dc71288330da207f40fc8629063639043c68dbc83ef01ac0338061188e011465e8d2103ea01f46b980df190a00e40fb8e250c3e47ec6de82271b320a3449986fb10f221f48f6926b057e01dc12a801d247e11761818cec83ef348465e8d7307260e241c7845d045608bc6cc82a91b7a0ccc146831b16a907d603e8d7303ea01140fb8c47089611542288c671bf638946ef8d2100ce22a465e8ced003a08bc40e813d1b7907de0fa80611bf611241188e2480fb07dc623805f00f907de0fb819b033a112c2288dfb1bbe01b48c641f783ea011402f806d00d2311c6fd81f71a4108e60b9807a83ef085410c8dbd1c4a05cc30e921083eb037c64281b980724f7206fc09d037232f40fb81f501be35ca0fbc1f70472311c26085750ac6027425d844108a2461c6ef41f583ee08e462381b9197a130404e872b1c4a07d411580a483eb012c0fa806700c608bc027472b8472311c00d804b00ee20d48ad81f7098215d42b1809d09763e2c6ef84bfa30e15149bd41f78472311c00d81b91826063c6a681f71c4a11542f9872b1ae6012c9258077241212fa395c1b9197a027406fc065014a0a6c06f41f79a9a1cac6ef87850c0a08e462384c10aea158c04e84bb0ad60e3c2b88441089607dc21191b11bf624f40058631234e140c922478588e62832395c239188e006c228872b25ce3664460821f107a35cc285c04b00ed14062278500837306e46238239898215d42b1809d09760e4c1c081970436377c3c2828708ea461a10dc493142106e626085750ac6027425d83930702065c0dc82850f0906e60dc8047043638dc109821f1a9a21ac712421b843636f40dc801b013a066c0cb81f70426087c9408d4d1c4a) (q (ReplayFast.packedGroup 6 0x3240378087020608d40118669000e018c032807d0a7e359c68a927f1c0d14fe003806f00c60194022800b120e248400d80771066472c29f86fb1ad634644808e1e8a7f342c9398da4846b001c0318065008a0a2c29f8df71ace08d4986453f800e011429f8c811ade006c31591be8a7f001c0228071032e14fc11a930d1aba31ac68392090df6006c698899100ee090c4198837169247b466982bf01c64f6211ac007008a21f4935807700f6006c11a453f98fa35ac00d8a6f2619040e59a8e0f089a37ca043c0230cd2001c037806300ca0324022800b0dae1c1449e8a59108e021c145886b000e0114064806f00ca018c36b88470bc2040c6408c6b120e1874986872f0da232344858efe82071b5c003806f00ca032402280710aea065c2b1801b00ee20cc41b86d123da08fc08184b708fe282c4c380a3057e36549868d5c8207001c0378065001601c40118103230e14fc1214103800e01bc0318065001601c401182431692040c9bd853f8d3e0dac0f9410380e214fc2a3810294b3001c037806500e2008c2f4860d047d24f601187050dae18d44908df718f2359c68a8df31c0e006c22a8a6f24fd24860118907003624844148d6f1a3a24047184921889a4d62483cc8118c631ac648844d1201021e043806e908f37dc63c8df3019b006c22a935880df03240038045004624840378df71b1a32c463c808f0d664a04419926b0da2211c489930f1ace033414582911bfe18e49658705120d1efe2b58389071e15c439c87bf0fb9241e6c68f811be51ace22a8df30882114c26f8dd280df001c022806f089a18744838069253218742268c5b25261aca483c44d120e006c6378c5b258231aa483c44d200923162f8841280df001c022800b004636546408cb9003620a403b88330da201bc68e80691ade18ac483406f8046365465c8c81000e002c41488c51c5219a4022801b00ee20cc8e589210c1a0324038812d24e601bc718863923fe24f414587690da924f6011800b1052011400d80771066211c96b49218192001c02280231a4a19b403b8835230624846fb8d8d013e46b46a049219a4a008c064866d200a001c038823f041601a40228d250046032433680771066472c41a91831b2a35246408cb91a3a0c0413788c524e6376c2fe8e291c624b4c716466da406001c00589210cda21ae22688299042112c707466d9bee31e422a84531be6374c5c7866c904311342238b3b1bb5206e650875b1aa11e7e4908d8d1b2a4b7c6ce40c9800e01c403680c9047d1e3622c810a8c4b36542298d88834f189440f81fd052e329a064c389000e019c1c9806d055201ac02280710046090c06486a90ec6069c6ce8d891aba329c6ca8c6f08a6477a0d3c1a70f1a32fc65c8ca3067632b23c6c6b3106649ac36889130f0a24cc52c8e288f0b35bc6bb934f1ac51d8e22c84de8d5319a431b87050d9d069e011844109be1d340d386a908a6358c6888b491266337443e926b10391aa60d3874d190234746b7891d0ec5069e65c845319590326038800700da090c1c4806707260aa4035804500161aa40d380c91972115465a40c9888201c4011878508aa22f468c8c7d1ad6444400d808f051a14140648ce5106620723c2cc811a3a35bc48e801b0ec7023c06488331692207467441a780ce01ac03680450ec6320468e8cb91ade24740d34763808a01b4035806701ea1d8c32e40f5996a346463e8d6b0d66006c047828d01e91d8e01186690c1a18dc2f4806700d601b402286fb0ec6328c64e8c5b0c3e006c03b883324d61b44489927f0c9633142f7872f19851d8e035806d0d6620d4419915b0da24c3c6358f8b27ce358a359c07b250208d2354c389000e019c1c9806d055201ac0118d5d194e36546378d0b1b22187c00d845523c64a046ce8835106649ac334863722b61b444898f8b24fe36246d292891b4217bc32586d70dee1b343ea8da889bf12a48c3447da07a3572081d1c5020511e601f853a88bb20a4992423582de318a0ecc1d91c1d086e256921a83b311f46fb41038332065c90940df8702158c35586a90c121f1203ec6350d9d013e2ba8563096e3644637821b1b11008e011804f1c2601f423c8e2480fb008c0278e1300fa11ec623407d8046013c709807d08c237ea03ec61d00f90296145823480fb01f46ef802308821e7a03ec023009e11b47094023809e384c03e800b014a377c5068023197a019c02d80631bf6311c690844d1c4a1acc30288a9254232142128ced1c76117400d84ed01c605ac6a685fd05ee040a011c1d91ae628340528ddf00fa0114005804f1c26008c690805d00d6311c6fd844d1c4a1acc45492a1190a006c22e87a301bd117645486b307260e041c7822b045e0a14188923e804702946ef807d0016013c709845d0046311c00f801b1a9a32143098762804701f422e80a51bbe002c0278e13027a321403f80230f09117609680c503b235cc0528ddf00fa01140278e13027a321404781b5103601fc623806f08ba1e3441980c9052e38dc31b87110a9a137a40dc04f1c2602946ef813d190a065c0cc897b034233b403e800b0a751e360528ddf00fa0114005878c88bb013c70980a51bbe04f4642808f018a07646b9807d008a002c1c98381071236641548285051a029c4d880c91b7a4f6c419923f103a11723c6c073103a) (ReplayFast.packedGroup 6 0x37c2f88407031e01bc03884111b22151c01c823e8a8f086c0114411a29e4fac208804700ee14fe419926b0da2244c98687848823328c208814f8096404206fc06f010e1cac01c80370c7e01b42f8818f004620a40a78cd7199e33949a784ad19e219a48f287051932011c5a380db19f2095490a80de829f021c395806f006e00e42f8882900da063c01181970a8e20d4419915b23061b4442b8783082a053c79e8081235a0c9e12a80be829f01b439580390be2053c01b80710726065c1c4914f055e223c122835d064e14fc69a8d9103c6118407f8a368a7f18fc29f806d269e385c5c884610a1e4dc22a3c17500f514fe0238b63196910462ba856b0ac615c48a7918a831f021c03784110a7e002c01d80370072063c2a386fb0ce247943cf85f10ca220a6005890d1226456c8c1926b082a01dc03d804902ce053c3108cca829f20a40a7479f833234f466e85f31bc61864325890d1226460c93591c100f620746d681670cb23442338c6fb007600e401b80230f3e34f466e8cad0be6011c03b883524d6460c48981e30c960bdc30d86191bce37ac3388de28f3f1bec01c80370046065c41691c3091602fc12a8847106a49ac8c18913235a4d3c9838ccf0c361ae43cf484780ee01ec0238175193120b60cc88c122b620f4486807700f64c1c023804902ce186c64e8cc50662496a414c0fd03c51e7e6a88d571aa619c6334872f0c1247fa2a3c53f16a201bc01c8d3500763624208803719ae05fc6c2817500f620d48ad86b90f3636820c7c53f00161044043818f00ee01ec025804902ce1884683418f80de14fc01c803700761044043809d24d6244c2a386710096063a338d26b122620d48ad80231aba358c3c28cd30df619a431b86b9260e35ec30d86091afe0a4e39785e8831f17cc41a918303c646b41d1926b122620cc368818f1102305c9868c110dc6091c1498a3e8a8f34f469a8d310be21bec30f864a8a7f1044043806f0046066c0ce872b0a8e122c259879f105201dc41a883322b61b4433891c31ac624cc00b80670a7d20a60cd819d1043011400b479f810e1cac359c07103ba08fa2a3c0870e5601bc0388023032e067429dc0c104fa08fa208c08700de01c40118197033a0064010801f003a029439586fb019212cc060825504fa34c46a2902d0a7e0a2c5a140c99a7a3374306827d03e60c0c121408780de01c401180870a76104400c8021003e00742a384c10192065c0ce80c104fa34f4667860b0a0a109a2a3c0710046065c0ce866d018209f414e8b3b1a7910460388023032e067420886b30176086c05c878304aa09f4460854705391e0e24588c50cd91ace20886b3106a01dc03d804d0096011c0248cb11ace345427f832702f636c2359d1830d66008c2ba81970ad6158c2b8819d0c1612cc21380c10a06095413e91ad26ba354c026861d0bde01dc99b8ff68d6713040388d028823008c005803b00721e0c359848b0822456c4628dd30cda34f437d90fe8f0700e400585750ad6158c2b882550822460c8d6900526b91046208819d03320134025804716791ace0cb80be8a7714ec6c64671891612b42598d9123863622052c197033a029229dc04d0046065c0ce80a50046065c0ce853b0176086c05c848b0966364412a827d1b12470c69a88c10a8f20b48d6453b8c3a065c01c8d350a7600ec6c48b510c3a122c43a84128a7702fc12a815ba35a4734218408780de066c0cb8199010e14ec2a390051bfe18643728671269e17c4486891322b649ac20a807700f613b4022804902ce34540ad83271b6205e49548ce08ce3008c0cd819d1ba600ec00b8533008a19c2336c4ad0966375a2a3c0230336067400c80030042007c2a3853311c214fc03280168a6715d40cb856b0ac615c40ce935d0a66374a2a3c197033a378c2998d508a7f065c0ce8cad0a66328229dc06f0046065c0ce879f014b006429d408780de008c0cb819d010e012c30f80a51b1a36744a28ca70206483c29dc021003e362469a8533896608d613e80c08207002c8a740a5810e012c037809d031e029460a81030016006401c80771aa20a4c29941038046086c0528dff00e2008c0cb819d1c2e1bec87f8d5104fa0304064ca0d096611fa052c61f009647a2043c06f00e2008c0cb819d1aba359c6bb804d0dca43fc698860d04fa00e412181f301820c142568d7b1ad617bc917406f8046001c064806f00ca021c052810318d6359c9568d768207001c0378065010e008c06480a50206018c022861f046a006c6378c7918c6241c644919123f617bc6398783191908d630f8007008a01dc41986d1261a08d4147920f1b1908d630f920f1bfd040e00380451b2a32046b78e2900364aea052c007001619b405288291bed029622686b2810f0324003800b0046040c043866d10421acc6fb408780de021c0118669000e018c03280c9008a029411a8c791ace345400d807710661b44986927f051601f47034235800e0114064806f00ca018c0118669010e02941c08197071206645bd8c6f120e18d490a8c950df210048e940a59bee32046b78d1d003618ac48080771c6220cc052807c8207021c0118669000e01bc03180650192040c11a853b1bee35bc68e890100fa38c229dc0c900de040c0038045001614fc43e926b00ee01ec3a6801b003a059c29d8c5e8a7f))) (q (ReplayFast.packedGroup 6 0x207c90685fb1bfe381c70186690c5a0a4a087c0df004e359c02580a7010e008c6a080db1ba611cc94f40f58c624b6a053c027014a021c011806f07260e2400380f5021e0cbc3958067014e0aa490193130cb90cbe04380a5004e001c07a810f008a008c037860118f2006c03b88330da20cbc0328d67103e37fc33487010c5a11ba197c393071232c407b8dff055e0cba053c087014a009c00380f5021e0114011806f0c020e4c1c4872b00d6019c28482a90e9a01dc41a822f083631ac6318c5b014e31ca20dc38f07120ccc0cc841b1ac6341c6518493011e268c26889ee8837176c20d8d1108fa32722edcdad195211f62498be488370e241c7833f0636029c1998cad092627ba07ac0451be61cac035806701e9043e2458007014a021c011806f0c020e4c1c4847d083618c43958067055227349f586690e021b3408785e88837001c0228027014a01bc0118c790156006c03b8837115a106a23ed1c908e711cc037441b899a37fa013c06f004e006c00e841b0e9a22a462f441b804601bc013801f0042106c69e8473253d11be36586a504de17a220dc023010e08d60cb819d02ff09f405c40a1803e00840cb819d02161d3469e84ad0469009e050817f009a021c03780270432106c03b88332396206c0268077106a456c0118197033a483c32c862304aa030424584b325ee378a20dc1990823019490b40a182fe008c03786010cd21c0420886a50d4e122c259825504fa02840268ac91a7902860268077106a460c05081e088231e4403743f98c5a1c04208426f8cd20e042b187bf0faa04aa0bfc007004601bc0bf80f700c60194300862d0cd217a4380804d00ee20cc8e586d10d9e1b2c14587d71a0e49cc3b48d7e81ef18b4334870107260e2407b91c682ff013403b883323961b44052806f07f205fc90785cf0c463224137821910350fe60038065004d0616311862b1aed05fe214847d27d61f5a013c0270835043e2b58389071e15c433240a58046029408741398046065c0ce80bb0172122c12a827d1a6a17fc05ac41322aa0782052c06f0f1601bc2398d890042008c04380a51b1a02d45a28da4821f021c0528d8d016a2832085c46f021502d622084470896176a052c0a5088202d4033806b1a16021c3958d5d009601bc31880230336065c0558d9d034e21f4935810f18de006c039881d02ce335c0918531086d043e3958071032e06749728d8908a23644081c4ad01821e8c13e823a814b02d40338ca7010e1cac6ae804b00de008c0558d9d23be31bc05291e2816b4f74043c00b000e00e401b803b003201bc011808707f202d40c28103044605fc0268671021e05e409c80790cda20cc8e5881a8273378c09c8cac821f002c00380370032043c6784671821e3702336c14f02f249b4438417f9ba633846a08db10bfe05fa32cc8351066460c8e584310b9e188c0f08d508c4b07540e78a328a7f066452f8a4114ea26e4536453b839228d20c2c00b000e00ec2208185054902d603783f90c66002c00380230c0219a438080b523fd106e0878d7687f30fe403740b5816a104633483810ac61b2c42787be87f3002c003803927e10a96152844708a237ca152cdd30896375a0c2c715095a136a05ac6a5016a1a9a0a7c5ff22d104be097896301f62602097c0ff01fa256a043c08701bf01bc2338a0c8193002c003803927dd021e005933100df01c4011806f010e110494f80c9089a114c45e8dd30a8e002c01c92508193021c037802308824a7c3128071032e06746ed844708a237dc70784ad01921cac29d40c988a2383c2238df7004211041c98389001600dc0978ce91c52191c65c82af008e03240399177106635bc42b863f26e2223c49b850f06324bbc68e40c982ce05ac3108d1c810f01bc0438d950192376c010814f1ade06146fb80df0c56012c03b8103054a20ca06fc087029e35bc025806f0192376c01080710046037c03b8d49106a183413e81f322b6090c181830519d21ae47164185810e053c6b7804b00de36540648ddb0042008c0cb819d030a002c03380df197201dc6a48835106609f48ad86d101824ac414ec48b10910616043806f033606740c28d49031f00e400b41858d66053e043806f0192376c0cc818f0e5600dc01c8ce91a9217fc0bf814f1b72012468e81850cb1053e043806f0192376c0c7872b007235242ff8037029e33a20c7c0c900e2008c0cb819d1bee063c6a4827d007203042568d02831f01340648ddb01be00dc67485ff009a053e010807702fe20d46dc915b0d721e6c71640df8192376c06dc5ff0042065c0ce807701b620d412a915b07f20302064c023007612cc90d408780de01c40118197033a021c0c780df0032008400f801d0e5619b406480c10ce209f414e40df831e021c037802301be10440a7841b082210a4395803b1c8e375a0a7c06f010e037c0a7872b007600dc01c8d891bc61b943cf414f80de021c0c780df0822008c0cd819d0a7e463433880811c2e36446b585f3029d14fe6b1914f009614fc03b46718c164b8a29fcd8927d614fa208c0230cda002c90d40df831e021c037802301be1044005804500ce086c6c887831ad5104606f818f010e008c208841b883635ac02586710d52453c3c1ccb514de24ca354c02308370e4c1c4841a8ce3008c1c983891b22106e20d86a88823) (q (ReplayFast.packedGroup 6 0xc0118197008630bc013844108c2119c22d8c3f188630dc37d85f1009e1cac00c80370072307c61380c1189e1824047890d269e192c625861b0cd247fc3978c52811f456c8c191c30156122c193404f88b630dc2338c43185e118461f86fb088230ac30f8efd260e306c48580670da2013c31b8b43087e0a2c29181fd00aa308a027c06703bd009e50680030086008c94f8c2f0012065c0138c43117a12b410d80bf0016006401c82551e7a191c61391ad1896306c43686e50521009e02180270e5608d49f74027801645f2004c00300460024027802700864a7c35b8a0c804f02949ee8027014a013c004802307020e3c02f805b011e029c6b38df319624c3c14686fb10f228348f68a4b057e182c94291d7253e095404f850503e608b418840a78012013c013805b014e01bc65a40a78012013c013808f00be01740228a0d004611142248dd71ad6346430591d7253e4c3c2828c7d10ee4da4672408f9b1a3644037c4491419009e052804f0012009c01180a90436001c053806f1b1a36242228b4080df017402f808f1ace31e468a861f00dd029e02d88dd1419023e02e805f0c3a2834222841d1ac601bc688404f804e000c0118d95188637dc052804f0436001c640805f00b601746b78cb91a3a18ac037c08f036a44b2027c0270006310c6ca800900460e4c1c4804f00be016c154891d13a1013e003929f03b22832004c02703360674220804f00de11d423d80a5001236546fb801700be016c6b792c119710296005802f000d00260048023032e06740bf80a48013029422080230726065c2b583890ae2067405c80bb04aa122c34980c927ba017c02d805d014e0aa403e852b001217cc05a8dd31ac64b0465640b5805a02d2064cd351b1200b409c408780b22512037c0270006010c61d8c4300de18740018043088211b40438c3681831ae417b900a810f17c401184ad032e086c05f803904aa309c49680aa809f110401380030046021c0278043185e30ec6218c2b00b2030409e8705186e0cec62540c18006013c0138043004611fc305803b09661514213404f809e02960418006809f013c01140878046021c02f8007009f00bc02740878dae110401380030046065c0218c3b18861874037813d095a013c61b80bf00724c1c12a8c27121a460c055406f988630ec30e84410046066c0cb819d08fe182c01d84b3002e109c06080450a0a095413e8c1f184e00a40ad40278cc6000c1c0856b07120e3c013806f04321e443cb822504461e2c3ce830f185e313c6138c5718661f741fe82f307de2dd45bc87e516ed01be01380230ad60e2403786690c5a1e2c3ce917080df02940058003010e0114037805b014f4fac053406f8006008c0cb819d0086312c615929f103e30dc0378877095a460c060825504fa309c055c02d0bfe0782052c00727ba00bc064408787260e241558c2f1b1a35740c280870143001c01793dc810f363402c8d9d0332016c02e8ca7034e342c14b887d15ca232c03f84350266293a013c65300461c0438987150006009c003929f010e077c0508d8d1b2236746ae8d89194e016422189448143001c0cd819d00de00bc00b4087844a30bc1c08389187630fc62b8c370886088c61983fd07de2ef2013c0230016013c013406f987630fc6258c371856110c776404f832e067405c869f0175009e011870107121c5400183930086016c02f82a9004e1974027402780160e3c2b8928524e202ac346400380460e3c2b8806f010e009c2208003014218cc0528715054a49c4888868d0a0602ae3c58738814b008c0438027000601bc05080ab014a0e042b583890432088c3c5879d0fc20ff49ee820700d2080c06d92030571036e2b5878b0ae214ac1c083890f3a0ff4220929f054a391425684d70a9e34e40bd853e8143008c03780ab0046021c013800301b60294050828f014d036e6b384470896358c59d8d6a814f0e4c1c482ab13a102866ff84470896378c59d8e16800701bc05280870e56000c003806700460e241c982a901ea4fac1c083890f3a1e8c1fe8d391395000e013844100de000c022917c8007021c0cd819d0006019c00b40038046021c395806f07260e2415480f5010e1cac013844100464a7c037800314ca0282001c0030042358c65681371bc50286043872b014a4fac1c483930552009c2208023253e0e3c050925f22da45dc49c833d014e11446888deb06422d62053c16f1a31028601180870e5601bc0388197033a040a013c06f014e009c2318a0c804f008c0378087014e02840858715004e02943008dd30a8e001c0228077106a20cc8ad86d101b601946b3881f1bfe19a431686cb0bd21b3c137828b0d4a0a740fe40db8ad6009c2b185750ae2008c0378087014e042c6e9854718f202940508007008a01dc41a918306024d7441986d101ee37fc0d38822814f009c052808700de066405380df1be6043c10c8d41003e0a4c6ff86eb065e374c06d8045008e485c658432f8046066c0cb819d0966005c060804500ca095403b8cb1106e0a4614893288527037c013802300de029c08782191a8218cc04386010cd21c041498dd3096617a41fc86a48527066c0ce882101b5043e052802701be029c043802300de18040cb819d1ace012c08781dd04fa14cc11780c1004236c42458077106a20cc8ad86d10826) (ReplayFast.packedGroup 6 0x11ee23d930a834f0d7c0d34c5b801a005409340bfa7464f3c0934093a64e09bc1df87ab032e0f644e6914d274610041ab80bf05960b440494669a29619a462d4c9186e20ffa646c1e905053226242807c990b07a411e4c8184fe19a430686a481b3005400980d898fb237c3b04c79890a15da191c343064531d61d782d11fa531ce173833498df0b1410083dd229113a6274873898d7005400780ba912b1d042c280fd11291f4e2d587d298cf0e943234085810a0912631c5991e15317e01780ba98b717743664c5787b24502627c2d107b20ebc90f493b826a24ea350c59d0d41312e061829f2659311e16b8d468d431a84621c74f0f81033e2ce84050f8a1a4435080ce987f0f541ab83fc987718c42f44c378ea21f0209bc2d7026d30ce1b8880d07662732617c2d71fe9308e611810e9857200c3ee4c2785ae3fe2611c38d034d0a863ff887884a70a84129493b879a1d7449d81a4983f0b2c2014c1b80b6036260bc3b91e3d0c1e1dc830707fd30563fd882898270f5c16781368d8f0ee41b3939a8087010c18a46638d8e198a46ecbbd11ba02f2608c6390d952f962f981e297af002c0914411862200f418742af855e10441554bbd8022002c05e4b91859a20625c7cc510f6a31225bdc24f015e4d7a5bcc231062505560aa928c9497194c5254b778c1a1a9a5bac20505591f4e3ae87d28c430b7c3aa874b0c4109463d8825096c7178c353415182aa054400b42e38f5e0b8a5acc03700720c4a5a8c59d10830ee43a9884096934f7c0f14b4787ce1e7a5a2c00b01b10c1e183826e84a7025c129412b8b424c9c09586690185213e3a987f904dd1f862cf83b70fc1046e08d884e8d6f19641db81970b3e09dc14e84770d6e158a1f0c3e126d52d0e03581608f7b0ea413392470f79197616f865c968308f4122805f0421024e0498398967b00c40914849822e212259ac80310f124761ed891c9593200c9cc429987a21ad414c4aaf87b2446a537c6c10fb5296640a83fe949b063429e81648faf02b413c87d7002d0c1e18393a2949718f43d24a3f8c86090251bc273061928ce02d805f055105360a6928c8257042c0618635025527361ec83fe8137159c056809a93731114756494585be0cca49ec1bf00c6446a499c3b5023602c40d4492da45606ea495c38d04fd2486017808a923b200c1ff42fd85fa0e62483c4eb27a123e602e816091eb00bc13f48e187b60ffa46ec00f02c122fe1eb82d1222522f6220864c9147091411e805f24492206018831290f31dcc08548758b5611ca438c0b104fd1d1e49587468f0716ec1f3878290df0b84073830c90d70b8418747b987421ee2344c75327651a1e1dc88090209174634485d10d0d219e3fc877302c61f1242bc75503da0c4a06dc0c30d7a036a427c1eb061921260f58312908f0e1c14341058d361012080c409093100160828005020120b632f872290531b1406148238ab6447235cc7b1049a0e620a3c147205107760ee873b062502de05b86b89043197c16981e5047920760cd82e122511cce069873283e307c408b83129037411c7e4831b21291f8608d90c88faf08f402f82448fab077418647bfa452002c913479fa236024435747918b76240a3c2c0970d5d165e086811b002d10662cb8418890f121c3574783a2de019498047778bba4bfa34fc10b0ee61a7a3a6c38d06fe0c3a399c0d1002d1cbe0df913702c11cae16f871488bb1174015471584020cd2389c2e1002d1ae62cf81b0823f167c1db811f053a443414984770d6f043400b46b3835e443401b922685c70b8c1cc45db8bb60c52357c1bf2236018c06c46a98076109a34fc5bb07ce042c0df911b0ee2018c92e4671802a058220cc419096919b6085807d018519962dd83e70fc1198e36485e88233166c08c4661849a498a32ec3df073119661db811e8c8f19ec9c546218bd215ac10783348bb70e3414345758e7a24122b5c76d0eee17a227dc2df09f5158e1db910c8a8f1afc36185e88a7f0f449c2404f8892013a299c61f14991426224922e89af17fc80944d18c3a3fda23ec445117d11de00686ae82b7183c0ad447387a2465209ec2c9027911be2d2913488cf17bc5a3408f8bfa023a231c3a50cc110d61d9939c883b007440e441b876e43721fcc3bd21d5065602892b081cb0654072439382da4a8a0d2c3cd0349040e1dc8102871f01643eb433b80d61882197c58524cd0c9e1d99392805700ac35c411f8b36047a180c03f10cd0bfe02b9272854b0f648fe429d832e23e2149c19911e90a461d881148193183406440bf85fe02fa053c60f014d09be2d093b6846b11dc790422380da4dc210dc041247d07861ed8bd711461f720efc3d9278507660d793cf0179046688681af012204620d3c201246d06962d58ee4830b1db43bb868c82ff16cc1f087dc82b7107c2cf93be827b0814361914882731b143ff80c2826f203c8b0410f87ba21ba085c5bb07ce1f72081c7530f8503de1d983d9273903d6032922481d30f9436287da81bf1dbc97040db87ce16ec06187dd0d824b82064c03904fa07ca060c01f0be6442205fc0e90e6502d6025930c814f00fc0d240a580ba039c0be8160814318dc365409f838a07344c7408f85ee078a027c059245d010e1138310804f0c6c43f400989521a92001c0030012018405040038012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c19a83830f5a0fec1f68def1b022e4c2978deb941a022453a875d0a7229b2297c05d02ce05dc66a80a522d6022c2b4838b0ac214bc3cf902318112e4e5c9834b02ee37ac66a4def80b2382418e8b93069605dc6718deb8a7202926f3cdb300b235826f1c6370da9376e3688d5f1b0e3b8c6868ddb1b4e0c747f08d8f1bbf11a48134ddba3962dfc7848d8e907f08a410b8231121620fc6cb8d5f0c3e3f6c6d1864d0be24a146c548b98dc6363c31b8d9e907f242c1168229042e08c41c583910f1a36ec6b8883f1bf2016445c875912020c7490683351a3e21f40c188cb1af6143c0528ceb1b760e0c1c583fb07da05dc52f4dd78f621ebc65885e91bba18440158e2e917308c410b822d12161e3441f8df91c66375c31a8cb11172374a6ebcd711dda38aa6e9c7b10f5e17a245cc231042e08b4485878d1bba35c445c883f1bf218ac02c8dd303fa21f44658d7b0a1e38cc01987af07161eb41c885dd0c2207b43bd8e2f066600ac02e8ceb02fa039c09385450115374e1188e33042e35c43d887ad05160a3c7158dcd8c6a1b52658c7b10f5e184c2f4483f846220fc5bf8e32907f08c410b8229045a35c46dd87b10f5e0e2c3d683910eb218a418e83351b6217a42f5860d0c22389c717872d196238ac41f8dc185161b5241fcd71063a18a403081fb10f6237c41f876499630a3c3338cb09b6335c418e8395071618dc1558e2b051e11a45aa478d80661ec43d78db11b82184c2f486170c6e303432891af0df638e43c68e189b831ec43d78dc10bd2185c31b92f1235e37926e0c60d0c2236d430f8d751afa1bc495b4db5981a3f6c71e4db19b6236d46de8fdb1b82375470293070df21e4c7064dc19fb636846f486510df21e4c6f84dbd8c3a187c6b44db98ca21b5c06e4db580661ec43d786130bd2185c31a8db5181a35d432880a90df635b26dacdb500b236e46e4928508ce371a6dccc0d1fb611d494284231c7a394c25491230df638726dacfdb250a38126d8cdb1235e38026d8c61d235e303471c8da11bca02a47c08e189b5b37e46ee844718891b4e2f885ef1bd1134e78184d326f502ae31581950da602aa408c3b3102136a68bd80330479242648482c28f9f1fbc3e74da59b4a28b43408a149b4b19fc33e8a169b4317c422292429b3b0ec40d44d9985ea11726cac2d7080136461d782d5080136361dc859326212b261f38ac898570f6c6154d898b6a0f640df45f7804217dc20a4b6989de2da26c2c6d311fd35fe02d808a86530f241944d7b8c56481a6bbc081212235ce17b8f46998b0ec46624a0f941e130c50a4a0b8992282a6b7c08121e20bcc84a4bd780262f5a6b5c3ad1a560ffa6b3c3b30f85358e405826e902320443e2493b85ba24ea6aec3e30b764cb40df81450e65355e34d87fb0f8132e61d9880f02092cfe4068cb8939b0f943ed459990121662457c581131521263d48247115e11ca410c32f0e824ad2351c36b104111de0cb8476873f0e7c59f43cb877a1a8a0dbc3cb036d0da61b4884889d30ec44e6408f8052023a174c2e909d1354e00f808090b3016442c4d5180c63bea6a6c65524ad217602c885c9a9301ac9cb4d47879a2d4a6a2c37b066d2cfe1d38b3e9a83154429e843c9a7b140c1884d398b4e16a44d74d358022002c05c4d318c7e17a2354c4b30d51176e2ed84209a570e141bd830e9a4b005400780bc9a4303ac09147c98b421f2259fc3ab167d027e2de809e8cbb066432e45978b2e443268cc4c31a312d665ac92269a3b15f42bd8a129a3326240ea89fc99bb33744cb4d158b42453404881d89a23180c303830e9a17169c2aa489d8c0a1092192c3cd113a0c92683c9c513b20ad4504488f87aa0f5c44745db8082176a04fc09f12ba074c4bd409f813e340e0e4895a99fb26bc0e689788e270edc389859706211ef634082470f7918be2ee862e964f15fc2be8a16930f27ec0ea89868c4b18945938abc8c4b073c0ea8a908a77189429d86251482074c547462583ae189229dc1cd0a7533e6305841e8d53182c3544cf58f5a0b7c7c64967a79a26140e989668bb70ed401d803f0bb50e361c6837f062933c62f284ea85c30b8408480f0928b018c032894499db42b40ea81cf12f533a64e782b5137533964a1931a99c3006c45d4cdda63626b25f7c57f0afa15ec5f74cd799ae07340eb899e99af2574669c1cf12cd30de1ce83a1138519c600886708b5b004c0058128836f16b409d81b691074cf444184728b33166461b426d833209b40e1425384a63262667c473199745143234cc58b3606ba470c3b111c121c630681f284db09b41cc485787620f6c648437986d6215a196c1e710e10ca6123837882570efc0954111816204440d4426d865a3312129c10b076227341f385bb037e0ca449e932d0186065c3d68cc50732094c13681a905624b1a5a2c00d1689035e006800b01ad1a8e351874f8e9e1f0a662c0ed0e6f1cdc1754959989625620d5c59f022206aa418c8310349330e1d08341065e32fe89391ce997b0d8c9c040b7877602da1fcc3f919311f4e1e687d299730ecc6314cb587360be20d5c0b30355069e17281a699634ccc0fd4cad87421eea653c76b194d32a65de8920994f1dd43464ca38a4a1dea650c63b23a1121e2b38486993b03f49da4825848e0e8c4124c9987623f8a64ac2d712b1) (ReplayFast.packedGroup 6 0x1eb443d887d249a49ac94180790a1e00843bd8dec852b35c46848d691aca05cc2f882948033029428f822b0c2e00646b88c2d1a1235a46c0844d152e49ac4898fdb0f0235f254bc173089a01ea00cc0a50a3e08ac00c86351c6631546968e09089a3b8c0b9931c8033185c052832b0a3e08ac1c8838b0666190400c831b184a347c68b844d099e2a5a41fc1790a0a3332353cf030a0a33aa2e8c441014a3114612844524a630e461085051e05006630b81ff0da2242c43d918f10ee245c2ee822b014a1ec43d585d1152e20fc14582c5059a1a9c00c8b53188a31346248aeb8bda2cca00cc617014a00646229295189100662ee861702e6448400c83488ba3177430b80a51bf2345c61e8e0102e60d2417685d1234a3f6c706877d1c09174661e844123ba114c6fa8dd50082086c59d84230f0e1e0412a8dfd0916383470286d90f6a174241fc61703fe1b44485887d24d621ec8c785dd0456029454b883f0dae0b4c5758b53188a36842248649187231042f68041167631225a9c0a502e611341a48dad05da086a575c0a50ca231140b9834900f20066176801903e52a5e6128d1f1a4e11348d28fdb1a5e1df4694483f907e1104575483f952e20fc6268e2b158b1134506483f8f5a1eac5628bbb17722e843c3883f0dc21fcc622817306952b161c1838b0f561ad45db8b9f0f0e20fc3f483ff172d2a5e3d687ab16aa2d745af8b610fca1e1c41fce35089a316228fc0a50486195428f45399be2111c62c451f814a090c3038dd28557315470484471bd90a8e18e83211a1d085e6168d69088e35920fccd611a1e36cc4808dc881c70c6c69640a5842e08a411680a503f20a8c071844116fe20fc6588f03250a14141558db31ad22b1468b42ab96fe20fc28292850892147c1c18391062218d46de838b06661e1c3ba854907fa0aac48586d10a72361c6b08dc31bce207a29cc5391abe342466a8d7d1b0605b417a83ef14a514e602c88ff1a1a207c69342ab855614e4324483f9b7a20fc2228d131aca36bc6c58ee30da2242c3c387811be21b4c37c8648907f36f46d98d8f1ad2345c6ea8ee30be21b4448586490df21e1c70642ab8f5e1eb43bd87870c6a0aac32440e3854607e40528441045a08a410b838307161eac3d6883f1b7a038c2978a971b66363c6b48d171baa3b8c2f886d11216192436b86f91c1a172c1fd8818952f111454b4b019c1211146f640e38ad215bc295803307060e443098f0308464a142768505062207cc05b80e3157337246c08d2d10bb33ec1c98e5281c70e0c1c883111b7a0e2c199873f1ac2343c6d98cdb1b8e0c8428980e310ba2dac07c8ab88e7f36f439f8d091ad233546be831f0a260bd45b5473f863a1cfc6948ccd1a2e17bc17a872d125e3f8239fcee310f6237c39f8513158b38141c98ce28e7f0c743d59253176a2dac3b2873f19ed2a5e6898d651b5e362c771831b02e24b2251ec613060120fe03082a3014a11041168229006615a41c5808b037e0e2c030838307f61584220930b221a071c29b9362838f33b40e3478d8a7628f43c681cb038a2b123c6cb0103a22a5a29ccd9f0dc236aa151c2a3014914be2978449089e3752297cdf5088a376228fc5ed0bde1b4c70e80a91c790aae37c86e51ca107e605281f905471104019917a83f308c410b8d7103f237e4114822d1b76347c47f831b10f6463c6cb8dbb07da05c41a541f9845208c46cb82171ae20294220822d1bbe07e4147828d1c561c2465d41f99ae236ec68f831b07220e2c1998441072a0a8c38482ab03f10a8e6b88dbb1a3e0c6c1c8838b06660e5415481f99b2e36ec1c1838b07f60fb45a940a5845a08a410b823107160e4441f86d1054636ec6b88d9703f2347c0528df916fe11a471983351b6244c2052c2a3046220fc368822d1b76085c6b882291b2e07e468f91cb0f5a0164315838f1fc235ec40f819505160c64052850f0a3e38aa0fcc7b10f5a01547f7831b103e185c0fc8dc11c550a8e41f91cb0da208b4114821707160e446ed82a3066614bc987861f0a72343c64f878d1a5a0c747f081fb1a2e0a3c23487091a4d1e363d68b7f1a2e01641c78d7b103e0a2c287851f1a4d14e630f87b10f5a01547f7927f03fa207c6e18dc905163732297c217054620fc8e58d090a5e36f46b48057086114be2348a0c8547085c114822d107e376c3c6890d22b60a8c30b861f0a7236f2151c217045208b441f8ddb0da21ebc3d6852f1bde4c3c0fe81ff05160c6405282a3157718ec294877a8547472c368881f03fe0c640fe828b0f5e1eb4151877b0c6a3c2470042a38f621eb428784331bd5029618c883f239608b40528cab1bbe36cc6bd850f03063542052c83f0da2472c1168229070615a41c58561241a331c6ef83fb1c120fb46bd850f014a0a8c67d910d1be6022455d879f0342324a6f9d1cb1af6143c6a84def8a5e085c41f91cb1bbe10c46b4453987220e2c10b822d16fe0cd43d887af196217a46b286111afa00ac66a8523014914be29791b30a7137ae6e68e0097270c646514539842e08b4114883f1bb6379c1c1838b07f60fb44ff452f842e08a4116883f1bb61e34488918f0da200cc6ef8de70a5e0a2c29c805903f60c7470445399b02379c1c8838b066a0e0c1fd83ed172637ac0bb8cd5014a14e48bd4deb8f5a37aa297cde70722)) (q (ReplayFast.packedGroup 6 0x31ea1a4c4bf0142029432182430ad2184c2b087b10ae60e5c6508383072228f422d8f030a06010c10d82751aea0d2404644bf8032147c2f680a1014a190c12184591962185c6b485d11c12174c4868917196218d470086670f021e1c7028e0d0f6a1a0c24584be8ba732c430b85ed0ba2382431a8aeb1c01174693e92d088b332c436b832b08b235a46fe804b0bda1b6470086351c12253c2208f030a0a140c671891f1c09116665886130f6215cc1cb85690ac2328431b84591c9e1b640464459996218dc22c8e391af217b4025894f08823c0c51e850319e6247c7254459880e1b64371873f1c2a11647818a3d0a060d26677891f1c79028600c80a11b5e0d246d9851f80d6148c22d8438869302846d78cb1069219546dd4349814236bc65880a5186a35840258643089a090c77386170f5a1b5c1958dbf0db21bbc6e18db7252a242c368886503f902866b080a5186a00640508db30c56111c1a482431b76147c6e180871956174403184470c56012c48589130da2472c774926b1fc210cc00a82ab0632143c0b381608a3f17c40528c35088e18ac02592330f561eb436b832b1b7e1bb43778dd11b6e172c40c82cb01b90d260528c35014236cc2238d610456181c6c38dd30c5a3bb46e140a18f621ebc0508dbb0c0e30ea050cd610032029461a804b01423724314864308a6090c1a486371b86147c2e8d3070dae1b641958dbe8a3f114c01084cf80964d021a4c5f10c52029461a802100961ec43d787ad0bd218343088dbf1b8e465c396890d121624148ad86d10cce3f740fe8dc31b6e0a2c38886cc81431ec42b987af072e15a42b087ad114a14a431d8ca108821dec2f5865b063221fc6dd4019814a1ebc1c587ad07220ccc28f822b003230d46b08dbb1a1e187c0508dc90692133c6d792f10ba2085c6d945d18c3e012c48589130da2472c9358fe1086604d415544cf814a30d41158dbb0692012c3d88573072e15a42b08613194236cc2678cb10c6a370c2b485610f6215cc1cb8613194236cc02080a5186a08ac6dd83490ba21e046e345d18c3e17bc027864b1b6e1b6459d8dbe8693114c2268daf1b6618ec65840a1814a006461a8d610096343c28f822b1b760e0c1c8927f10fa1b44935890b01420d242208453089a36bc6d98a3d043634f4781434988ce371c48d8cdb003a4c220fcc4530c99028628f822b003236ec6b08d0f24fe1b44485861f014a30d416982751b7e07e42268db301422bac6e141f98bda3584687927f0da2242c3ac861f03f2192c05086d91b850a5600d85ed1b89006628f822b014a006414a83491ae2347c025862925a205cc43e926b0ba637740108079088236b449f82ed107e17449d781f31c5e17744258926907f002c01e8ceb250e494a2e9c22b1ae24b4443e926b02e6174410d82ed127d17461158d71009609cc2e98c828693147c00c829507220e2c19985d106920cac41f8d091aea0c7c0b985ed0db22ccc531844108a635942a48f02907f0d24195861b052a012c968887d0da249ac4858aeb1a4605cc49f82ed107e0aac6f0483f8656086c1398c870ba7006c03943498c360a5436b82d306921944324844108aa114c22685d30bda1cfc18e92d110f6237c3b087cd107e376438f8df0907f3c0c10d82ed127e05cc41f473f9ada35946b487631ae90d26485891112261b448c7926b25a23424024831f02e60d2415582ed043635922e8c0190c36147c14a875904560e441c58333152e1cfc16985d11a1235e402481730e221c3c3838d6d1aea11542f6864b0f4a244c48d926b19aa007403c45d18e7e2a5c30d804b25a2448c368844108aa114c226890b0c9217ac2e882ed127e05cc69387111a3517463d887af0ba2086c2f486371bc91cfe54b832b16a617b4691873f1ae92d4e30d864912161b4459992d116a635e2599cb330096253a599cd09063e05cc5cf855114c52a5e30d86d706562a5c6ba8d091af217b45a9864d1216472c17f8b3296a71134599c0a11ad12a5e36b832b0c36012c90686d112161cfc6938d23252a11340508d1686571ec43d5832a8e7f012c906887d24d605cc03d8173127e0bb4025920d10fa49ac1558441089a17440508de51e0628f42818cf30726392a050c7b10f5a02822e8c7590ad215bc2958dd51e0613b428285030e7d0a5611580a5188a30b4612861f052a2a5c42e8c4d0c6e30f448085130ba12a5e93f86d11216015430f80a52246192422085f10bde30e462885031e0521763d887ab0dae1b64624832b84ea2dda14ad27f0da2242c30f80a50f621ebc3d68cb1187217c432486d70bd2183462486d90d96313200cc51f04560e441c58333014a1ebc3d68019052a085c62a42958f5e1eb414a8d81042f18ec10b429580960a5431d8e331a5a3b8c0b9887d24d60aac6f6807b08823c0c282850310b90aae22992a4852b012c3d887af0f5a32c42f485eb052a0aac10b80271a590aae3d787ad05550a563d787ad052a0aae10b8e32852b1ebc3d684531bda085e290877a8033147c115839107160ccc05287af0f5a006465882950556085c6d6877b1b7a143c1958915889a114c6ea432b814a174461e429586562ccc14a8c45185a245461c429596662a5c14a4b338f5e1eb468f8d2d1a2e344c6de877b0a1e10cc9478da0952f0c6c0b98a9711fe3b8c6fc4a978f5e) (q (ReplayFast.packedGroup 6 0xe0c04e8285057a1d8c3758e10800302941c583910032028400080cd00a2090c6b88043066a38cc03a8df904e6010413a832b010e33aa13ac7ab0f5a0b4c168845b1e06140c2a088190f4909ce0218e33063a1ec42b987af0ac21eb46ee843f05a607a413a8273058a17a471384bd190618dc24b8b571c562ea435a8ba6887f01ac71987af0f560cac675891f010e38bc00781eb03de1d5c2a4853102c10cae073852303022d0a043c179123e24fc71782ed275d01d6050800100a235c40668019014a090c0218e3325a221f4935804b085201d46ee8dad00424bca03ac0510002033400c80a1014a090c6b8804308521eb4658864100ea021c16280dc810f38cc10d82ed02f624fa03ace3305a61c3c10d87a505da246c49f817919d5010e3d88573072e15a42b087ab087e12fc6ee8cb1194218d46fc8e2b0086389c13a832b0d5a12cc38d8c8300ea3842021c4bf1bba0e0c3d58391010e110478185490a0614143c38e2f19d6010c71a817905ea1ed452e4087897e377465886351c5615a421f85610f6215cc1cb8ca11bf21dd402583830722021c65d87811c5e147c6758043003a05e417a821b0f0e01e41698e351066354436d85511701147e0438cbb00c632c430b80e7231a024494c8c82897f1e0405284070a3e008421f87b10ae615843d584bf1c4e09d419587070d5a0b3438d8e2b096e478c8f88cba8a3f11044528dac897f38bc2fd843f07060e2c3d58391097e147c18881810f0e38d465e817b07e21ed4539451f8cea38bc20385730ac215bc0f9803d007233ac2868c83097a0bd42778497170512fe010804b04e6320c24b8413118220f4979443f809602943d787ad0bba183430881ef0c2607b47138e2f1bba12fc6fc8dad0c5610fc5c981fe897f3774717804b0f5e1eb4452852908821dec18c843f03fe175c6cc8ceb01ce1544523443f804221dc43e915b24d600ac2fb807919d613b4213c16724590d26052807700e611046d681790d4d033600080a5188a014630386551ba5011e3d887af187500060508019014a190c12180cd008e30b461c861f0be23fa461e83490002014460e842702861924220885d0e123132213c61f121a456c291806b014a10fc31b8c4d10ba109c7418c40884f029428091c31832122c01c8273244d0d260528fe9187a187c3d787ad0692242c368920d03fe315418c8aba869302947f48c3d00d617c430f8523069231544a78649088221749828c4c869322f44524047819a029432182430142011c026847d089a187421383490ca1109e2268295922649ac9b24047819a02943218243014200640238d651baa012c14a92d10da2242c21384551d063762213c61f22460d2694a86d70656378214acdd50f5e1eb46f683490a5218ec45285eb0ef6110480a4047814200642f88453008e0a54213915b121a19340a18dbd23663602213c0190142011c14a84530be24b3c276842724d6244c32681430bae35f425f8d9919a9109e00c80a1008e0a54229851f084e17446be802b19a9174622985f10f5e1eb4025887f05560c640bc8abb19c5147e2f88453259e13b400c80a1008e0a5425f804b02f60aaa25fc0e7007a1ec42b983970ad215846b48d81114a32842a881ed024d0a5622985f107160e443ac861b066a1934486890b22b61b449688d691afa01ac0158cd50a463f9a023c4530be200843d887af0f56184425f861b0c9a2434485891322b61b4493592cf08264b44276848b0eae07ac0f2830b0d5a33546ba8179052a01e46368047244e329225fc61108a617c43d885730f5e0e5c2b485610f5612fc2f48ca10c2e1934486891322b649ac967842709da0c2c3ab44bf8f023822213cd8119f6012c0bc82aa86931ec42b983970ad215846f68ca11ba903360668349089a013430980a10f5e1eac213851f1afa140c781875708da1e4c1858d6d1b0612fc66a451f9962185c22cd2211fb5109e1a480cd1962029432182430142006422c86350a4a1e04658861707060e44213804304360b4c13a82730ba2174c317816702f2147c03a8c608c5f113496645d38036007463045d19c964e0c679451f889a021c28f8fdb1216244c6a8926b193605e403d451f9c3a33dc71e846d02f21b6453c4427889a32c430b86130082039c0c08505084e3c0c236851f1c32387404385ef196e018c42c451f889a3ce44858fdb1c961b8c03a8533191e12cc71e4459819a0d24226804d085232c430b80a50c86090c050864108b2147c7298f7d1fb5147e30987af0f56140c781875708da1e4c1858e211cae33ec25fc6f7003a05e4937865088b3113402687ad129e448c2f685ef0dae0cac06e8e3d058a086c48d82ed19de05e449f4349819a02943218243014230b402c83490a063c0c220846d0f021e4c6208c5518b21bdc891434980b232c43098041014a0e0c1c88c510bde0d24781842309da1414610804305ea086c1698273016e306422c8c55241a1cb449744598c6a313442e81a115610d2602c844108da253c6208c55009e18d462640cd9962184c0528643048602843d88573072e15a41c58561072203346168c3d194218dc19a8c55189a0c7442e80a507060e4451e845b18423c0c2818c5100860bd410d82d316d9033665880a50c86090c05087ab08b212fc1a48d691bfa012c13a832b0c5e1c6c2598df5019a) (ReplayFast.packedGroup 6 0x1b5c37d86a509523102050c04b014a014461c8001044e30c400c861f0882028432485ef0f363142050c6fb0de2310426f8c4880a302940008227009630c400c861f0be236843268649187a110437280431899012e000879b0032012c369801900a21b44485813f014101d613e8b7680970064050844d00a21b444858001044e1e6c025934d1b45012e000801900a221f493586d112160284226879b0096400c03a80190002089c92186510bde1bec15e80871c39029e2f88453259d028602886d1121621f493580190c3e0004113879b016a32c405080a706d6021a050c04b0bda17bc0508e051c7a1154801845b253e323a053c0a708aa192c37d88b8814f364c6fa8637014e386205ac0010f360144368890b10fa49ac00c82270da602d40a1845503f3114c6ec41438c3e192c0a18d8b0df6376205ac0010f360144368890b10fa49ac43b915b0096006430f82270f621eac05a844108c2363c6ea900300ea00844628c7b1bfa122c30680c984fa1ab205ac6d303f21b4c6c58dd500863794053c6e50c91014602580190002089c028844108aa114c226836b014e362c0438d92814f4c3c40f80a7010e37540218de4810f021c10d40a79c3237d43848cb6810f01041ca8383010d02862f685ef1c7a38743b18e0480a30064000822700a2029c0648795014202d44d08df08143008405040c980320144064891324d6050c05ac04b0002089c00c8051014e244c93590031216207c98780b5051637946578c77012207f493f8d1300c607fc7748dd483ff1ec43d68de283fb37943d887ad1b9a37b20a1c0210a1503263698142814f187c0258d8b004217c40508da30c9a17c4486891322b649ac967802b055613b466c8167007a0c0c09380e702de3432050c5f10f5e1eac18286110eae13b420a91510285014600c8001044e1ec42b983970ad215843098cb100a2028405386371942367c6d384671b461e548d28daa814f02846c7934d1b46184c3d787ab060a140c3ab40a19962012c48591cb0142367c31b936f1b1d02860538d930dc60282053c91324d6012c03b801b25d231c2050c91324d6243448b86130096187c3d88573072e15a42b080a10436095403b801b003a31c466c80c91b3617b433385090d0a24146c7848b1942029c6d3872d1b450286181934719b1014602580190c3e0004117881f00a2028470c86fb03fa0c141818e4b19e617bc00e84cf0c9507f6025881f261e3304309861f03fe1ec42b983970ad215841398e4f19423804806900300f6322c0648e390a66242c8e58d7b026a349c03181fc84e7012c40f930f198232c43ac927f0c82349c03381fd26fe322a0fec04b0192024471c918d0a66039c4898cf324d64d1a050c05100324c3c65880b50516187c02581ff000218d405081fd200609cc13a807508ce0af416180c91f0231fa161cf811c290af630987b10f560c140f28e3d191e12cc35642758032000430f804b03fe4c3c0288cb10c6a028405a828b03fa09cc93f900306321eb448591cb1af6143c06e836b000208bc11382c3057a09d462e42c384ea319215ec22f044e018c96380770ba609d606487a10e5109ce02590030632331c7108c930df601dc03d801d02ce33ec18180c9011a14cc48591cb1af6143c09a8d2d00c6464a0fec7ad24d6244c6dc40a1996218d431b930f196638246fa927f0df6345c80680630096400c03b8c7b003a02447218ce280a30064025881f00a2244c9359003014202d41458001044e0e541c187ad01ba1c1497480cd850a0dac10d40a1a5d2322a028c04b103e32c40208019000208bc03a80510c6a2cec71c405180ea012c40f8cb1014218dc02840a1996219043b18e3880eb1bc42994051996202d414587ad1b721902021c7b1072a0e2c3d686370e120aa436a4019800208bc6b880a5188a089c1ca838306d6010c68f805100ea3774020821b003237e42258e11010f4ba459d828480eb1104622804b080e36b43d0878f0f3638d47198e2f064218a439681ff10f6237c3b287610a1e1f347f68e2a80a30dac1ba822f014a311402582271b2e1ec43d780511bba008403b88351066456c368881f1c5601d46fc86370bd217ac30692cf0826389c27684911c223cf46eb81ef0026049c675407592021e3c71940518096365c658821b003209546fc890100a238ca021c00106be0dac1ba822f1ae2029462282271b2e010c6ee802100ea021c050850b014a311402587b10f5e20d4419915b0da2207c71586370bd2375c2f581ef19d64b3c0739000814311447088523126e2d0c2ee800f03e5021e0528001044e08bc1af8c4506d6010c03a8d710096365c3d887af04aa07a42f486371c560af437487a11c6901d66228ddd004235c46cb8df91b5a18ac03a8cbb032a21f4935850a80eb0084031850b106a20cc8ad91cb1af6143c9638ceb00561e6c71740439ae2012c6cb8cb10436095402180518f1218d471a8e2b0dd20af2021cd71003237e412a8cb10082012c6cb8395070619040218c83050a1e8459d8e351c221bf42259003106e47b41f982c2808700646fc8cb10c2e010413e92e90096365c3d68e1108964b0465d80630122005c0738ceb003a01dc41987a10da21ca493281fc80330954658804b1b2e18dc7158019190609f471386df0579006665886371c5609540258d97072a)))) (q (q (ReplayFast.packedGroup 6 0x109c691407580a2012c00e80090002084c3d887ab00ae363c7028dd50df63f6c0108501121a31ec8ad91c3091603246fe40578f621ebc69840518012000410c87b10f5e37e4713863f00e9012e00e80090002085410982190f621ebc30b8cb10096014403a8e2680a3000410c8213042a002400e86171962012c02887b10f5e186c02b80758c1a17a202bcdbf011a1944489926b047201dc69140518012000410987b10ae60e5c2b4856100a21bec30d8d8f1b4e366c3068ca080a3000410982190f5e365c71386eb0c1a1e64715404b80961bd43778d96809701446d78ddd1baa186c6f68651122649ac11c8d130a52012a028c6170b9e008424884131182456c41e890d0ca236ec6fc806d00f605cc4f68d1e803b002400082150426086405287b10ae61ebc2b08c45186a30c461e863f00da32c42f48c390bd6183430881e903da312462886f10ca2243448b915b243200746268f3d188212d4248840f00ae1a0c0288b8f0c3631643c38c5480af0e0c1c587ab0bb2015c3a28bf51a82406453f83451785015e3a086791659014648b85750d0500766188c4518921bc461c85730ac21eac358937318821c9425a8491170a2fd43a0840e801300740008219014a0024622861d042630c40288c390be2015c46589131fb6192c62886f90f26316202bc7af0f6201d40528001042608540048219188a00740288057184a01dc62a85e918723684488918f0c3a30c461a838307161eac3d682090c7231341fd83ed26de10b48bc91530a22160c5e787cd0eba2e641a5834702ee208203bc5250095015e00e8001043202940048c4500ae4dba03ac001043202940048c4500a230e42f8801d0c3a084c6188215186a1ebc1c1838b0f561eb42ee860d0c2207bc0f68c4918a236d4378890d22b600ac61080750866143c03b8c2505fe31543c3877b07fa316410083ef171e050c3918bdc80ef456c0158c212432012c0c080e718aa049c39684ed0e86103c33b890480eb187402b9179184a13b40c0922c80a300740008219014a0024622861d042630c410a8c3507060e2c3d6861319620284104863d18aa194448591cb085a0fec1f68b950eba2f3a00cc001042a084c1c1839108da006200ec001043202940048c450852085410983830722110422291dd1872310400cc01d1e0500262148001042a084c10c80a507060e4400480190882112c6d68f031c22007628185050622021a00cc001042608640048d97009a10a43d887af00a2184c8ff8e2b00ea231c46688ad107a006400d801d190633ac97485051c224dec24584cc80eb01446588617009a10c2028c001042608640048d97042a36ec02684291bba008400c8835106620e48ad91cb231e01d4715875b00a232ea03ac04d0f5e1eb431c8431085e189c2878e3300961dec3c38d1f063238d40b992dc80a300846cb8dbb0f5e0e0c1c587ab0f5a014468f817305fe38cc31e87810f0e38bc1fe8e350bf60fbc96e8415069a0c643a0877b0a7a29ca028cd971b760e0c1c587ad02f60fec1f6834b063213fc715862314ee143c0258e33141a1d742a88a748033000410c8215069236ea004c00104261ec43d7861d089a006430991ff00821ec43d592950ca21b5c0288075235e38640048e3880eb1ec43d58d9b0012364a028c6fb0dc6367a020c44d0c3a01349104019889a01340008215003236bc9a18da08033013423e80191bd201040b3817902e6337c689850710e501062268041119a20f403d4041803237a430880010426362c226861d009a0104689805118ee01d4489926b00f2007466f830b019501d63d887ab181a19446f086d700e9014622687af003601ec45d926b1bc2244c8d787991bc9012e3d787ad0c7a0cc43bd404185fe1e046f64019889a18740268458800302940008019009630b40208d6508a600843cd8d7d0f1e3604233890d1226456c93580a7005613b466a803d0606062409380e71fb23422020c0a5009630b4000822700320e541c18613008235a40288d6d0ec64b8c06640518ad2184c2b087b10ae60e5c6508d8108aa1e6c22d8a3d1afa3354233801d122649ac20e80771a1201148124041814a012c6168001044e357c00c8613008235b4236902f09be31b46708d7480831e6c6be85ef089a013465880410a1213446bc890b122618d48e5926b1b020bfc03b807b1a1200740b38cd506061414916404b8032000411380a500960dac05a813f187201448ee80871881014602580a50032014448586d10002089c61880b5187a016440f8c4d071e0a2c0a1863518aa49fc6128375261e37cc60e413f80960294000822718620064028890b0da24c3c60e80b5187a016440f8c4d071e0a2c0a1863518aa49fc612806306ea24348ad85f1088a2164073879b184204fc62841438f621eb436a40b58286012c0528001044e30c400c805112161b449878c1d00ce0dac1b8861f016a0c64486915b045e1e6c3d0878f18a2316462a86f924fe309429192c7184200ac61c83f31962116c8c3821b010e2efc31b890e8287012c0528001044e30c400c805112161b449878c1d00ce11043848c4d103e01548128c24827f111401540b583f63f84145828f187a07fc62640a18f621eac36b86fb0de231040048c4880a3012c05280511872184c00082271862006430f87b10f56028494a86511892) (q (ReplayFast.packedGroup 6 0xc7c2898b9d041614e422685e90c0a38d2027c06d1c1a31640008d5b0f621ebc31e85e90cb6030471a4045808a395c027807380123832027cd830c56011472b8dd10002356c0138c59003e1ebc3d687811caa1aec43486d1071e3fbc69780630a4a33243bd82970c6a3942022cd83008a37440008d5b004e316400f920d10ee21f48c188cb0d763954039806b1c1a013c78440739ba200046ad802718b2007c6c18045241a21f49358d2f02e601ca027d2a10a71009e6e883950ad20e2c1c8856f009e36ac013805b00be018402e8cc90552360c7068d2f06660a3418d85091cae14ac2898b5a804f009c0c2c7b1072215bc6a640278002356c6e8804f1b561ebc1c187ad072238d41a28b7f1c1a18741fe81850f02142c26b830f1c4637c437d8449004e00d45c08d8314961ca43bd8ca724e10ff60008d5b05e61e0472a41859c6a0d145bf8e0d0c3a00046ad8dd1009e36ac1c183910f02142c26b830f1c4637c437d8449006a2e04394818524e10d1671a80011ab63744027838307160ff41c88e570f4a4a146f88511068a0cdc28384d71c1a147e31f91308a0f060c0008d5b05da0bc468080310a0e48b21a2d2851be200046ad8dab072a1ebc1c187ab0a52340401881870a0e147c1768757024e18240738e49050234bc12d831f166e0d14524451f8002147c6ad45298002356c178851f89ae4a2c70645118002013c11e450b8002356c2f9850b230624343248da10de237c40548e488a1700046ad91c126163402284c0010f16228a027c509046e38d410e8d83009e37440008d5b07160e449858d01238221a43688ee31a5e060c8bd800f006a37c42228e0d16fe148c19a81608a1308dc71a821d1b06013c6e880011ab60e0c1c88013001601fc030805d1c1a34bc22288ff1be221dc9509183061e470468085038a0a049a027c04f0a0608dc71a45039ba200046ad85f30c3e1934486890b23061b448e08ee31a0234bc0bec03100ba05f4045404f843a360a013c0011ab617cc3d787ad16fe383402c804f1ca218d443f80270632328c697450186f64432142c285050202448ba447184b211c20dccf231cba05a473840078372001a26fc00f24b113461ef814906a64982267c4c903da11ca266c5b30fb112fe2b085690b990fe640683f8896b0b4462b446787aa119a259c34f233d125e2d3847289270ebc491449187b2364223ec7e72635119e1a7926088c30b2c1a5445987a221221b7c36f23c10d661d88358887f19fc29f4433902a32621dec395077910c622484551d3d10be40985cc885b161427180fd1041109e1ef81be882f1a2405f4415a11e41dc2229082882707b43e843ef9d560fbc75c440f900217321f7c4451d9d0ef60008280872f4eec9dc405780ae36b21a6c80d1eed0d2e1d883fa86930d7c9d6434786e2200c470430387b60c0a195c0c30f0e1992188ca0f098e282a185c44d1d410c163ce878b02150c0e401936685ff1fd43dc42c387ce0ac215ec69b264d0aae3a9880d04dd0a5634e93b085171a6c9d841d98b420efc993810503b109e61de869d0f8509d61de901c84e7080412fc35f0479076634e81d884ab203c34e933e84731e5c3cd8e94844f0efc0d841ff875a07fa10bc3e72785085646b849884270ee4188420987ce1aba0ffc2df069e0c420fec2df069e0f5419941fb87b24dda0f7c5a70f9d07b68da85c283d30f648b241958636302a055c25b015506261f193c28287156c886413f8d76466c1a340cd98fa21ea065c59d0f8903262568279017902d622989b8814f0f8c0df40a589de105a002c1a102ee0012050c1950baa1a12043c3a90cfa15fc3dd407b8052097a03bc59310210066945801880eb18e436a4057922a30f42228c3880a3027c4d489728097259c4b98a0303a2263a021d1dd188211346fa402b9bf237742218e10803b199c36c868480331ec43d6863700861c4436540098f5e1eb410b400180020074220928b003a00240008219014a30f46fc845508a637d400c8dd4803b00240008215043200740158db31bf20144004802b0002084c6c782191bf21ec43d686d70dca3044700402b8002015c306863f003a085410982190056365c6c38d9b00a21ec43d686d70db21b2c6cf402b8002086410a801d0056015c306863f00da27b4911804a80a30a54328404b9c2236dc70a8d1b0de24d6a015c01d0012000410a8213043200ac30880571b6637e46c786fb00a23754025865080a30004015861100ae00240288dfd043237e41098d8f0df600743d887ab00ea122c24986ad04fa31ea03ac5f100422284209405180020864004802b0c22015c6fc82131b1e1bec26080a50f6215cc3d785610cea014425a847f1baa12445f191ff0e49014600e800104260024015861100ae363c10c8df9042a36cc6588617181a012e489926b047201ec68b816702f2338c28188728057007400082150432012c01580750c7e015c65885eb247201dc377864b121a244c8ad926b00a236bc11c8d1280ef377468f8021092201243b34075805619d4025801d0012000410a8213043236cc6fc8d8f052a36d2028c0211fb900ae025801d0012000410a80510056184c02b8db31c0a0a547ed402b80a2012c00e8001042a084c03a860d03de07b46df8de11b3638f46da890d1226456c93580a7005608e403d84ed19de) (ReplayFast.packedGroup 6 0x114888929f029e13b428280730c922434429918326fa34ec0028cd080eb1ec43d68074804f00643d587ad10321e4c000839107060104187805f0e2e00041ca8383050215a41c5856104ba06bc0138b29153e0754598425d805e4c2c8bd910d06310136020801f0c860132101c203043a080c00c801f25161eac3d6825d0b96010c506431789c60a3e2c28820840b14148ce855301ce14aa101c0190082007c10187af0f6208142f48317067a190c000824526160e2c020838307f600041c880190f260c3c00f928b00b20d142a790210c860a3a1a2c019003e4a2c3d787b10bd2190c3d587ad10321c94305828e867b190c00082450f260e0c2b4838b0ac21eac3d685cb26160fec88688190e2e185401a917b063306fc0e343178f5e1ec410285e90402080c00c87ad09fe49ec00f86430082000412280190f260e0c2b4838b0ac21eb430a8035129a204c40a911b0116061c88681c685eb00d4210425d85962e420a7c61b0c32393a063ce1d1b6e346c1c98ce680f338141798db280e30c7c684406d9b5e0bcc6f4401f803e1e7400c40598002016469d8d5505ea334202cd1db05e60bdc66d40278002009c69b8c7104c2366a00fc041003e0164036800107220e0c1868d971b760e2c1fd83ed13b901b6026800124ee08f202cc0011a9636ec026823d00be0bc467581870002352c17892b919d501360008244803f0004020801900b209045068dbb188a007c68f81730002352c1c18391018e01b431f8793061e38bc6a082f312c5007e28f80011a96311400f8dbb1bf20134063807102ce01e441a91830d761e4c71740719b76031c622814f00e1031e0008d4b188a007c3d587ad018e1c7c2e58793103238bc0bd83e905e63ff435d414f80020e0c1c8825d029e46241878297807e140a0a7c0011a9636ec1c18391061a053a12ec0011a9636ec1c1886f01ce053e52a8cea80e3015c5064059808201c412e821d0002352c6dd8d7114b6003c018803519d637740a788690da20a5c47c85251c66483402c8ddf1bf10a5e6b8838b07220c6419a8fe1114a37e212ec0011a9601046dd801907060e4468f825d05da0c3c18691891bba08742ff802d1ae201540f188690da248343be8e3284bb01c40008d4b008236ec12e82f305e238bc6758031011600c48b1425d80e2010410e825c851f00ac5be425d9a3e36ec1c58391066635c4103c31b02e22942038c183003209742b4838b1a3e06fc0388719040e32ec0da89a4840f389c70880011a9615cc2b0805b05a60b349148c830976081a038c041003209742b4838b037e28341478ddd1a3e38440008d4b1b760e0c2b08391030e4a141868ceb221a38bc01482f100e237e40008d4b043a35c46c286ba80e3347c0388dbb07161eac3d6839108522dfc22b8e33066e233c468831f222e250c5738b7116da2dbc55593950dba1632147cd1f0002352c6dd838307160e44203802b16fe061c7198337061a33ac18f82f113b5097638f8f888363022c01881b0841726ac4c881c512e9081e24a8261137507e60fc8455089e30e20fcc1f91881062e00085f30bde3552015c52f0055031e0218e11188a112c6fc40c19b2e364c2248d8e80e7320c63f844918f501ae6b88d69089235b2013c00100d6009c6a7406b84b60964643404f80020e541c1827f253e0ef2022c7030cd101063d08018804f0974634401d97fe2d9435a8bfc803301ac013878f0032383400e8c59089a00046ad85f30082490a00ec01d141a006470684451be2009601a917a803b395c00c8e0d004e00046ad8395070615a41c583910ade34bc2958513003a360c19e8901064211142248df11c4608cc0548dab0502392412d8b38803b08840134019804e00643d18e348033011472b80270002356c2f9861b141a009468080c12306243400c8e2308aa316411986490df636aa00cc02700e6009468080c1230624344368919008a395c00c8e51009e12ac00e8c96809f186c0008d5b0be61ec43d5864915d61b5c7868e48803b00046ad85f3091612a47248261003900960008d5b00e60c0428285dd0c1646f4724848b009e325c01282611e7e0c5c4368cc91086031a027c0730a0a46f418085dd141a12ac7118455009d03060008d5b011e1e6c72a407380e62832035c06b1c6901ce6f880270002356c0358e3508a63164030818b253639444908c97265618fc6c182331b561b94147847080d71e8c013404fa6563162022c78f004f37440138c59009e061471a804500e600046ad85f3003e1134921890d2306081a022c0011ab6061471a85f3009e01146e8802718b2395c30d806b2516383422680c12486059c0b98179121634bc68091cb01ce24c453b406b830a00040138240809f013c0358e0d044618fc1c5839122622242035c04f004e37440008d5b0f620e543d78383072201ac71a86330bd2180c30286011a22087c72a85391c9236ac14082f304b62caa103c3fd03c501ae0008d5b004e31646e8817b0181013e18c8dd10002356c0138c59003e0e2c1c88d83066a0ccc452820a808b37440008d5b004e316400f838b0722011418c804f040e360c199806b041738347f0887723061aec72a877f07fa2f9471a4207840e0112027c38b07220cd40348336808b37440138c590f621ebc2b4856f008a01b40348e0d1a5e05cc0278e570a56))) (q (ReplayFast.packedGroup 6 0x63a12ac5a104a90f8640b8f7682c70b5440a8c3e80831dcc1f085650082058c8d586c10d7a4f1c62185e880830b9c96140199082040c1dc87530aba156c34a868b0082037c1c2873900321f622ebc7750ed617a22eac6bd023117461ec85b90ba207a20e1c5b902ae070a0adc3bf0bae056c2ea80448bb302bc05980168baf00fc8c49111092d175635484968ba716e40f483d9229a4e8c2e8c02d037d173e40a82d5193116ce98d82b5197d139e2738153021a2112004c6c10011147e0a3851e8b5b0f8c39981ba80e70ec41ec807284270d541094599902a07ea28fc3d90a3e4aaa2cbc1fb04a50d161d883d90689161e953914d274600b49964575890a17a22b9c03b1169108e21b84390bba002c2114553a29a349420b44d786aa44e2253c4d7084110be2c8842e88a716d42ca85cc85cb0ee43a98866831f09241be82e50502063c253444d889a42ec22390da889b114c22690aa8a7316343dd85891311084e16f8212821f0b1408745338b6a05440df44a9895233e2298c3bf1a2914be33a87e3264d14ae1dd81ae8a532004266452585ee1d1c0f1405580aa4afa12cc2591211147e2ad81be8a230f4488f4299848e0a621cbd3b9072e43a42298ec48a1b19f4492450b8afe401c1974509a3ee15da217c5b509aa10ba283c7ef1461033e40683b3019d140e4058f0e834f034c068801702a2069a05fcd25017d050e0a181be80d7060c03544ff8bba108a276c58701fe13d226bc00b0871025604a84a3237112ce3a893b2894f0b2489e4497877e1f2224ac423084a11ce253849f09ee15da238c00f00160582232c7ef0fce29ca09fc0ff062d007e3fc813f0ea2007a1dec355077901c61eb807083f70eb40fd40b5889e02d2230c343127511663f5849682331fec08c406d801e01b2224c3d5096500ae400802a88531a4c330440f88ca4a6a203c0011a09021e3f8808687fb02c43eb43fb927a1cba08fc277023d0fb633888dc877b0f74310439399f2176a1c7c3b70b2d0d1616b901881b71ffc06d433d85ce1ce2199c7f918c50c8e1ed880305610c7e1a082dd19690c6e2758e6e863313dc8fb43158fce0692186c3150f360c3217fc78f0f020c4a17cc3510e550a8e16e889484bb15fc17f42578b3a355a113c5a70fa1082612b85f4808b16841134043841201140218f94808b0c840229036841341540228f9c840f1f94239420585ba11620dccf23037205c40bb8e5a84070e0c88641f98eba053a0c5c73b05f105fe1bd8332829f0b74191413f8ede1da49e3859882331a2c08c87df0ab6159c8ae837f0ce504661bd838722ba157c33940e3941a132451040c79b4a26ec4e0867b138503060608e771f4605e479440c18182398c0b98f46818305b40b58e92814b004400580ba811f0f8c8fe407f8b76082203dc76f0d92273203cc5b3081d01d615a91ce80b30ec42ca846b00b24432039d11b127a0462038c37108c101b600a80130e2501ae47c800f22f501666c4802d0549015e2d9880707b61f72026c5b50525011618f831b2071010e7ce831d1f1d01063e2855b01be1f72016c091006e3c12015c77302fd009e0338438803f318c2cc837d06f646dc3ed80198d824f1a004c5b70ee21f62002c0190f26010400f800500322834013818b0012172c321800107161eac3d68391048208f438f878709c2206419a848b07d2010c015802d1a76371c66d8daf0052023c8aa80a48057190c0008241001208f42e587870f561eb438f881907d2010c1c8838b066a0e0c187817d261600ac03089db008a01e4222806c805b00041c88383061e15842b7850d00b201346688cd519ee337c016831d027d013600081771ffe34cc69f8d55063a2da2021c0011b92356458080612616013467d40278032010400f8005141a00242e5864300020e0c2b4838b0ac2010c01a823d22f61c7c3c381bf1f0a06bc028818700fe009c0158ab880870004020801f000a28fa015c2a300e23582004c02b114e1e4c015838b07220ccc00480431ac236046b68d0908aa0c7c6168061004d010e015838b07220ccc0048643008607e403080270546038c6e4402780020e441c1830f07160ccc01389da808700041c88383061e0e2c19980090086015c15189db00b200fc282812700264c2c120405780020e441c1830f1b9234b402b82068087010c0c683010bba14f421b4057800237246ac82f31ca5010e03085491a8217748ea402b8c8600041c5839100d6010c0158035250a1e1c19a917b00ae059c0c380c7089236cc7048ce31c0a350c151807a80af1e1c0218643005600d4045800107220e0c021864300564a141878013052e031c02c84491b66382418e89da809f25a44fd4005941a080c00c8041003e4a2c3218001070615a41c585610f561eb41c8856f000a087402180570f26172c38f830f10321e1c1f4804f007e08142828181084a108419b85dd095608440d785ac809f0004027844d1b66350c671817b1ffd013e0008c29186a3084026c1771ffd011600085730ad215842b78d3f088a4d72002c04d00be006400f928b0c8600142e5854f204200aa002c38300820e2c1fd804100321e4c026805f000a009e9858058800b013410180190082007c0138643251600ac01a804f01821eac3d688190dae001403a8724800b190c015879303161e1c00087ab0f5a) (q (ReplayFast.packedGroup 6 0x182c3078d6689cb13949614725935e1fbc4cf4723935e1fac4d546ff935e1f9c4d646c3877e16848a693cf2746318c39146ad859a1b0c5ba4685936e1fbc4e2467995c21a04590463b967e1b1c31d466984020902328c3dd240916e60e685b88547075c0e682a2800f000400345b98b721fbc3fb8b228b732c0c3f58b0685472bf40f48071054514460e981cd15390a8e0e981cd152507a6334832303d10a6614c8a43039228e214cc1d3039a2a420f4c299054607a44e742a3853228620f4c2990cd2157453d81e9018a05642dc85a703a6262430d85d300e6091c50b8a130fce1a142cc8a150d5a0adc28842998532276414c87510cd219cc527874302ae169c3ab89d51362174c3f5855513ad0a663a88669054619440f480c5150e055c4ba845912aa221c14c895e8ca30a8c54382a30ea21d942d382a30ea2055c4af87610ced0a8e334875b0ea219442e986830cd21d443ad86510546174c0ab8a31145e0b9c4e281f30e490a8e2e9867907a2169c2dc807302b2174c1ec8157018e288426386b50a7e1bfc15182b3222519463288762893715f446c88b109351d8e0e68b1a8ca31d4432887eb0ced19462d3857d0ca207343a88b168eb71d44334875b150e19a43a8875b0ec61d963f589748ec7169c0ab895f0ec225d23adc1d3039a1d6c0f480c502ae26444be89950d6a1fac12382b70b4e14423b0c4c7087d1d6e2be8a99153a131c22c87eb0b4e07b23abc1d312fd1d4661386688e8f26543f389928547270c4da89b3054626fa3a2c1cd13491d0e26389d48e7f19fc56d45578762155a233c4670249130e2618a0c8e73091c76a47378fce2a1239ac9bd0aaa288a19bc33706fa0ffa397c67b0cfe2b8a395c99501462712382c4c712e918f63f28cce8bff4d249a8440d8fe61032184c7fb0e090bf618482fc8a671fe431e4299856e0a621e6c3df0a6507e61e681f889671bd43e340198ff20062004c7ff001101063fd804087fb0eb42ff410f8492043a17cc3dd05f109f613e83fc83f304d40fc44178966105a08fc197023d0f161e283c713b1186e0ab89ba8b67075c0e78a44881b19ec656440b881a102c30d439d81f62dca03ac39d00e90e861d085b28e4b0ea415b8bda8e47305c6928126817f45341df85a1182e318c0ab80be8e3f074c55f46ad942a286435a89ce83e728844e886b51449011602281d713fa281c5048d0b136d01164bb897912be342c4b5403d83e600f401c80448c7702fc8a6423d847a090c019808a800f092400342f38d5a1e92143c737050d0b9e51784c71431083631d8fa8831f0bcc6b94007841a063c0038398831f0b9c107818e8e37156c94b471995020734588471783ce23d2389c7e717e91c46032805b04851c3e052892087ef28dc0d4426b80020ebc13583f68e0f288c3fa89fe8c33197c1ba86188e0b00242ea85e88e0727fc3fb8a208deb1bd43fb87ef0fea303a37dc7f518011bde5e587eb179d1bd637a87e70fd62f7237acbdf0fe22f822dbc5b727511bae1da91328da70f0c1e289c88727107c3078392847f180411f46cd8b0215ec56746c9a1d21b64876412f825e26344b780f913c51af651084c714210b4e1dd910c83cb0794169910e8d772804503832f13b91ae62bf857b14510bf600082fc86173aec05a830b213d11361e383d11a8d0fbe22683ee8d5b17743ab432d84920b14196423b86be08ea196c3bb06591aa6045917b00b606f2125c387127a092a353c5b907c6446c0df81530e651a960e4898a8d27073c4ff4677935607344ba4673933207344b0415782ae14f44d28649839a25b22aec96b039a268a295c963039a266a17dc4c714410a1e125839884ff20348f74253839e26920abc1990b72056432483bb035a094c1f18249223606fc068855d02ae02c449981a90a5600f42b0827f050e0e641648e3f054d094e32483bb0ce6174c1ec86770fc60ffc6c882fb04a61a0e33c8a310fe228ba33cc7e70fd628b233bc6770646289233bc5d3144619dc2dc83d9035a01cc2e98bef02b2173c33c836706960acc4e88a1107a2288435a85ee8cf319e44e98a1313c6289c1d28ccb08b119e62d386850cf21a0c4e3468593de0a8c4ef46838b4e19e432889e48cf30a8c28584c713e919de0ef896c85f716e41ec81bf02a624f40cc893304961e7c8ab8d9d0ac20bea339c53d0cd327fc333c1d712d90a8e1a182a28a0f19843fa85068cc328243f38bcc8ca3116426381ec8c9b262c325c1d312d91926627853d12cd18fe009800b024d18ee0b58f508127203404941198ff61b1408c93a90ab603a43b787690c764f1c621463d8796037a31dc0df1399154e25985528c731fe4061810b0d4218d63b486628c671cd441d409b87c609241dd8111028616b439981470136446a0a1c145020e050a317c5e1201112d61d784b4855f0b24157411187760442313d2471269147e056851e8c470b3c85f4621900a4ea230dc827115518661698c8484e309ac13883988c2b1b3c332461382c20fb407391808c231ebc8d046098fd21fcc6024607a5aa05720b1c3af02c5180e9bc91bd230110ce3998b7a85d70b3c219426d8d7209b406c82ea8bff0f6c40193768bf70ec462345f786e23ea22f7c5a70fe24e3a2cbc8030b2d17b62ca846b221a00dc2edc3df0a6602448fe455da74600b48a6418f8d1e) (ReplayFast.packedGroup 6 0x75c4b143258b5e04ec3ae83248b431ffc36287268b370df479d456b86fa03c22abc00f001605922aac55502ee05ec73345559d2e05d47a545538f1e1e84085452f81ce4802248c4911d121f4a248c5ab092114962ce88090d361f043a4810506f61a842ea80df14de17a20bfc37d02fd14463458695278e175c272442d885a05ec0b88e7c885b3a640b78fa6877f138c1fb431f8cde12f217cc3450bd107a62ce81e880fb042c061876900fa152448342678ad60be201ec3bf0b424d2c01e4075863e091c15a88971126221445982670a5e01d21fcc8f7113e49021e3c3c710610fb60808a0c822f02749c84101898a0402084c109022e005a1a2c3dd04020d7c2b58c7281af035c6bf42c391e2222214cca3514d603fc529424f950a29a43f98a82826f0dc41934097826e093c03983fd017d01ce09b824f05fa02fc2cb8045143a01cc05f813702be046c04b880317460d0c2fb41518bfa149208dc13502662bc204bc1cd15d101ce05f87ad026e0a641a281d7265a01cc1db82df0cba025c4fe8151069e046a039c0bf068a0a642c381d70b7604dc0228a1d13be27f450b842d00e6284a14cc0bf026e075c0e98299166a2af205fc13717da04dc05f824f83ae27f205fc0bf07da04dc022851107b20b0c5f383f903a62adc565880d03f61fac12743f987f218ea299c80d03f514461f68137008a0b0c28885330fd6073458645338b4e04dc0e68533053114460e68b0a8587102c05fc13703ae27f409b83ed0a22169c02282c3017e2f9c4f781a508c204d43ae895313be20bc32c9135142514ee8a28086858704dc5f5853b026e0fb405f83b10a22169c2bf85530d7a170c47e8943010e0b0c4dd45538afe169c4e7820712ae236435e85c28a7704dc1f68be88a672bc40d28461026a1d744a98ae9105e196489a8b088a231fac38943f7834a04d41fb43ed87da04dc50c43ed87da1f8c17e81370fce144450b43ed87da0bf44048511852a1b0a1f6c1d7026e14445e28bf707da2e1c2cc853287db011409b8bf3085a2fc417e80450a66173c2ab83ec8a6704dc38c451185fa04dc2888bc10b321572288c137008a28744ef846113de155c4fe4345826e157217ec137017d093e2308aac82c70bf41278016826f075c0b187e3026e07e41a285330a2204ac37b4511868a058c2888137068a2f2a299c71f068b0d141d981f907b2058c3f18c90896726543f58990868b07e409b8163068a165c3414345826e058c0e989910fe22b4a0fcc1f9013e0d1466b83db21ea18ea1a2c09f03f2058c1a284b30a231fc45e644b3826e07e404f8bcb068b058c3f1885683f333f40b181370a2216e40b18045068a28742be87eb0fc609bc39d83bf039a0aac59f8aed163a327447188991eee07e4259451182c604dc0e685110fd6074c54c44b395ea1fac57c43cb875a3dda1a2c68302c504de09b82c719ae04dc2de85fb00a109e609a813315dd04de13c813707960d143a18162892304d43ae913487db0ec41ec859b198a1acc1f681ba891b25042468946879709e409b8163039a154c37f413787961c7c1ec813702c6074c3a343cb8a7630bc0b1427982c61f8c13c81d309220f2c14a89848797058c3f182790922198213cc1630fc616f413c869d264e014213cc163039a1bfa0b1c1d702c509d62ea87fb04ea09e42ad83cb0a661d243ec86c10bd10cb62dd83e70f0a4cb2163c7ff02721a7a0b1c74513fe058c2cb82c685f704d4099899c82a30544953416383ae058a135c24f0ca1058e0b189fe834f0cb40d3810e84271d4c1094163944a0b1c0b181cd012626920b1c26b02c6169c17d873482c7011450e81630b32011450e84b309d30ec440a8f7713e112ce0d2846112a226cc67289e684d7011450e81630b4e15f42e784b305f6170c45f826a87ef1d74918426b8cb20ec40cb88fb11fa445c47281a50a562d341a782df09d20fdc13580f3061e1cec9da89d308b2289a259c045143a058c2e785a70afa0bec2e1807111f6445c25989d708b228b2259c8fd128623ec88b84b313aa319c4e3452b975a11644e44163839a0ec42d389ad02c633744cb89410aaa445c26381a5135626741ea85d30a560d3c52c45d385ae174a0b1c57d039a169c0b185c3098e26ac16a85d31e6a14aa2e9c3b108c23e4c4ce416391f6445c0d2899d06b6058c77589ab08b219ca259c4591441102e1d9834c858f074c4c542c3858e3e4a072c0e508150a8e2d28bfe83d3203460b40bf83a62622022c0450fc60a8c0f480bf09660b0c2dbc5b70fee1fac53a45b795161fbc53844b3808a07a405f832315061fac54340bf8b7a0a8c02281e90b6e12cc3f180bf12cd12ce3f182c3096516de15181e9008a0c8c2db85d3144a1fac0e989908b6f07a402283230d050b3e166882c83d301143f181e90b6e0b3c54382cf0e6e01143f78a688e6f0b3c02281e918261f8c2db8737150d0b3e0ab80450fc607a42db82cf12ce1d0e2a985068d4f1fbc4ff42cf808a1f8c0f485b705460b3c64c81d318261d1a022c96d008a0c8c0eb89fe808b075c15181e903a6011435e89ff05d6262a022c2a303d21a9c0e981570b7a011426e898b279e1aac06390ed00e22062022c2a303d21a9c0ab8743279e0bac02247438b7a012c1678ff885471d0c1518a448e87073c1518a6903d20a8c0388d028c1f))))) (q (q (q (ReplayFast.packedGroup 6 0x2624340897c8367045c511414d820204ec1768ced01320f8c9e18a1d029a06cc3438551130e34640b241b385da04046768099029a04ec1f193c3143a154407181658b4a092c0aa4163837e0c4c248415593d607544c1413b932a0754504410187fa0bb409d805102020eb40b285cf02c6287432c815512da289450d83bf13e105561b3819907ae0eb416f8251077a01b40aa41658c9a04ee1d682ed0202248c04c4117937a288450e80871282445c5128113834a27c2081c3a90a19040602289a481cb03dc51140538276138c3d385a90326131c33d85c30936156447d88fd1296120c240886111da235432387b7036e11bc28a810109320ddc39e845d0ebe014c07240458d260734022896c815b0fdc2e14045808a1a9413b939f0d56044c6ce81b305da16f40638d25177a02b408b87bf0a1e154418884e121da3c643c981b503fe05947e140ad80e21a92022c045109e06cc02280ad0772073c0e485a90b7a1e343a9884106661fe45a8801905ca040c1b6855b158214f43128ac7156a2b0c263813b0b8623ec476846f0eb21e9498987d8815b0f6c19387fd06ca0c1c04f4045839e07340d982ed015a07a417e93a50cb201445338a75008a29ac13381f914be077609d81dc83d302b40e7834e815b07241b386c703d20aac1e083d726a6262405689d0810b07ac042414d86da0ee43d5821305be0534084819d04d50bfe3a583ce81e30b7c0a484d106a6053448193c50aca0344084818d01e216b401982fe861f0e6420d42678ea6125c0cb83b907ba0b7c1aa830f04a21834133438fa2161b2a151c59f08ee0e3a0b1c5a7054505561d683e303320b7c0aa81ff061e10440b143cf8eaa0f3a081c7f902050f3e1e78663018512460dd81bf247a208a189c82300761c6a106c797062504161068104879f1d543a5877d079d11f65fc80fb15a111960f58880887f3f2484a816d1edd0fde382896a879f198c33241c387c6139c3f0873316f6070a028c11713a202641e783fd075a0144287809f19fa0aac32c897712de1ae43f383f7102a3ddc20cc971081b07744b243f78fce027c2d2867710ea25444ab894311b2021c2e1895f0e0a06b42ae43cf80a2334c02885b3148109b63fa84c7081901462de805119ae0ff405f83ad04da07342d28659135e0f3c4d386ff102a138c7bb83f713390f3e4d5809f135a06b423242698bc217743bd42638832038a08bca1d04c6274404c811708fa10fc0e483cf0326122c0228365075a055c19180ad274a0a4408993910d0602742488a2f145a27043d4826889231a0c0ab848b018e16a402284c709220adc4e289bf08b225441f6c8d50aa20fb2248c9c30a7e28c2056c4b3132225f4056899484d3091c134443f82ae0c8c39189ab098e34e44cb843f135d09a698d83a90d0209a223ec48b273e011208bc26313a211f4248939f039214cc4c493a5022d14ce13b86a4822f285450b89890c36045c15b44918c9211f604c89a485b70b6c58d4465932e456404e82b7848e0adc313808685b71ad458b4269928225242fa888505b61f5413441f983f229b220dc6fb17950e663f887f71799098e1318099162a073c5e4426381320bf4131434f83922afa17eccd704ee33b2153c9cb0fde2762143c57f010e13248034271a24a1584089819706ca0eb41ea82df06b209c4464426d855607a417e424b83da069204cc09913a101f62dd819900f906a60cc81110776050c481893d168e092c14381a90732199415385e101b62152126c7ad033219b4126826c869748b431f892c865b36a4121420d841a05e40b98f3284bb2d146bf409981322782032c065278104167408e9d02da39b204cc099020a2b2412e4105820a0ff404c4105813216ec1f38199265a4a9c49e832d01b204140b08cf5076e259a082c0450d6e259a056c2b70835026604c8105015a097451284b507b24e643f1859901ee288422c8951128626f445b8a2284bb02644ff40ad93fe02b456a84b5015a16641ec84350a7502b61ec939906ca4494056855b0b722aba082c64b01320d2c3f181fb0132192c1a58105146a29d42db868908c9041604c864b06961f8c05f834f07721674082825c869f02643258661069727fc29989ff07b20d9c1a7897907a228ec2cc834b056625dc4ba86b508b217bc4a8896b128606b4043895e869f0eb404b8a251316166432c847d0d6e28741a781f313e2124450d45cf88fa01121a7c3d9069e25149e0453b9322264c4be853b08b1158e4c88993010e25f223ec59f255617440d7407d8ff2167403e407380e6295a20dc5a70d6a19fc9c642638a7a011212ec7e3182e1bd2058c2fd025602fa04cc0990cce02c44f041dd8eba0694744846e81634e94426409993a2199c04c89e103aa0db4056898a813302c44f0407fa54e051499682170b761eb40cc859f0a9201fc04c857709d617842f285e70ed2036c30a40b18cce0fa41b680b1109a09dc9c89125164e156c3cf9391013a09dc1c283e7083628c44e28d0714321cec3de40b18cce0db4058853d143a21340899391224a02742ad890303ba44942ad8903143a288c4f889bd08fa451418a41dd986e285c67489bb13de091c18a895111e6250c13181dd04b902c60ea8277131502b608993910ac602c4056855b028e06f460d818c8b731e4c13b8b5927211036803840c8b5f) (q (ReplayFast.packedGroup 6 0x27fa057c4371e821794179407b81d21b1403d82cf059a1da434680ff015d04a6349812881ff154426c400980120ac41c2837b01fe14443a7830882930df46a24145853205141ce414788724d5c03381ba828b03e407e8ac08287042c061932d254e1d6435880c5025a2b3c5518aa908de0b0c920412995fa1fd458c407586820e6c8a693a3013a03cc03a411f8fea0fac1f98b67169e0fe45d7411789ea283447484090429044e2c4826c8163059c05841078762173a080c5e1068903fe3b584e480a30bb402840bf82ce02fa04bc167012d03de236849481c700a40a8403d8a9226f401e8a1a81a7286410389ce8197027415b8998807b1544069939f007901964d68a3103ba27da01ec0cb007a011403280d30606283407f857b1a7203dc071850a81ef034c18180f681ff279c08989e481ef28c451680ff00e2275a01ec0d3101a09bc9d18045007a01940c38797020d032e065939f01a5032e0698065019603dc1918a0d02020424089cd39050d04264d681c9132504064d581c9132103de065810900ca28742d28a0d01ee07244c88287132503de50e85a501ee26b2065c0d306de14f4069810900ca032c1b98117056614f440683b30af616f45068a1d069a0c9c2d284e3020e061c10e81830252170c47e88e502861cec3c084f109da1024080840509c2206c55b41018af6170c47e88e50b7a0dcc1d9880d02861cec27688f3086a0f041a683a307d2059c33a8101023e044c27041438f8a35bc2ce84e08253132451789ab03ba27d208fd0e91ede3ffc84a41138cea0e8c2bd84c1095a170c47d88fd11e6239427a84ed02020bc41778dcb1b9e082477741019fca09942ff82470201041e1d9834d086a283440683730226183c0838405083d045e40685bd0caa1e5c06784e1062235ba089c241111e0fba083d111001e002c01f8a4c8197034c03280450b7a08ac114821b101a0ecc1b98a0d069a0e5c08380cb09c104260328045133607244c041078452246c9d78557031904064918aa681ff169c2678a0c81ef03dc1438b1f027e2c7207bca99050e2a6a078c9b7039e265a069c9ff00ca094a063c2db15c902be32f85a080ff07544ee407d8e562862032c54901a601f4032807f015e1e4407880f70b2e284c5d589d3178e0d0406340f78b0e2fea078c0d300fa01942c3807f015e1e445f78597027228a45098bab178e0e941e18341137e1a0407f83f481a702bc0228b88818f2f1c1d08b4a815f01f403285970f2202bc2c3809913fe274451189bd01a627c2057c07d00ca085c50e85a50af601fc953812d265a161c2cb81390d7a170c47d88ed08de1d64332829f0d7a16f426e86ab0b4a047c4ff80c70a1641844e182bb145901fe084807e80cb286c5128065015e01f40328531029628749e293a301e6289427185a70af6044c4a8895711ca236427a85c30e764ecc35e40af815e28442a884c2815f03c408f40658a7a019403e8a1d09c6042404c80af01e60532057c1090356167c0ed910d015e0dec0a381bb125a016c1ba818c81e3169c0aa406580fa2894078806501ee27fa032c10901320e6c1f481ab229a02bc0a393a3020e17642d3857b05160ae4080806512ae23642e1855101c501960f7852b0eb20d840328338821306ac08481450866051a084c3e30b5a06fc08381430aca15aa07fc2bb144d01f650d898b0212077c50e84e300fa026407f828f01c901f64c5807d0212077c50e85a501ee188c35e8155023d04061a083c680fb1b34022898b0322075408b879100fa26fc4f18a0113e60e9c07b82dd14521e9c3c889f3265a0314401903501860acc62586b10652274a03ec98b022e085c50e85a5254e05140968791265a16ec0ea8191008a138c03e8101029218844028099168a042c07f81290eb20a3c67f8517138627dc4eb88ef05ba0f24412414993ba281c07f828e80fb085c50e92a7028a011403e80f709c6056408fc04513c101f650e84e313ba03fc1478a070c7201f208bca1b022e262c08f814903be2874311809909c6056607f814d851e288a0a4c1d50322011409d86bb136e27741cf8a070f52250407f828f09c628740ac818913d6113439c89ca823f075465c89fe822f286c4c5811f008a07544ff814d0982077c50e84e307b2288c08b814902c619d42c6894711ce27843a084ec829b077c50e80450b4a170c47e8943029a05562858a22829b279c4f288b71365047e4c580f7021307544ff410187ce4a9c2dd87ad0332167460a8257090e468a078c53d1439034e15a8cc2810b25bc0e689a6808b01142c0857b0afa034c04280971472196453e4085808a021432c88ae810b034c022857b0afe22bc04282ab1451034e0228579224a1524366404582020114042809712d902164b3865905da014466b811f0546070c3f085a30b76004c06993c1143a16b4096808514d228244f583bf140102160eb896f081a25e2022c04501e2269413b93911a4a44942ad836d05da02641f1911b16b21ccc9348797010a0a6c88c40f182020bb467680990a9203c417f83691ab903c608082ed19da02641f193c301e205340d9813b143a0db40b28155098206943ae895112a6250c41781b703d211bc09681bb037e058c06885650ab6159c34b82e101a604242d6818d23ae00bc25b41e9940207544c641b793fe288c0ea8c370a72) (ReplayFast.packedGroup 6 0x64457897f132201142a889868033002400a8019078a00f40ab8a1d0b4a04740d68d1d0d7a07cc209404184a6005200fc7790e29005600a864b003e002401e90c113fd007e004803d0082007c0628050803f002400a803d02ae287400f8051013204fc2c0819f003204ec4e58a05140201142a2898680a300540e489a4808b169400484ce803f005400f81d312ee067c4b38c33013d010624989fe803f00544ff80e5033e0424004803d05a20dba00ac98b002a01c44ff401593fe005400f8c2700a2006402083d9020e026450e83a50b4a25b405f80f1090e01cc02289d1003200241e881f3044d01162bf800912a2255c4a188d90f76170c33a84c104c5010600c8677008202fc0e681ad22b2032c4cb40418cee01443d9801912c201040ab81ad01d2157403a863d074a258a00fc98b13fe002400a803d02ae287408e8111003e011404c805301e60c5c50d40538a3e367200fc9ff022e014c4ff8009007a00548608009007a06b408e8157143a169400c82e7003e28544d180d3142607744a889ef128609c419789de803f002401e81ad00320b9c08e8157143a16942bf84c7144e26ac271819303ba007c0434053801200f44ff90c1001200f40d6801502ae28742d2857f0032014c50a81ed01a5014e004803d023a27fc00a8157143a169400c808513a2014c5138a2b134e278c33d863d0d6a0f44138904d06ee27cc192828d07a5014e00a8009007a047404289d113fe055c50e85a50afe170c47d911700a6081c03d812680a7002400a803d02ae28744ff857f003228bc4d789e904e24e4402980c2810b002401e8157143a169400c83a5022a289c515863d13a5007e3d3832f0e82123200ac11f003e0054569811f003e005400480851972203c04b895b213a00f2042c11f003e00544c2406586f606fa00ac015010a01941758065020e287400480990216044c4bb4065803200244d681cd12ee00f4148815705aa28a450e835900c902165e68015801200544ff40458012026c01e401f823e262c51189ff0126046433b8085143a055c2058071001201149d180f3229a02742d3801f133626644ae899d132e11641a182dd0746220c4a886751126062c24b401f801201142d38193039a007c4b1896112ca0e8c10240858232002409481ad008a102c09581cd12ca077459f8084825700244cd895d08c22672094c50f0012025c59f840b083225ba093c009034a14aa00ac255101e00f400a411f803228c44ca8a09023225e40e68093135d0466004827f0079030e00c89f8800f09241ee86110a8e0b2412483dd0c22030c10780070d1e0a0208bc009092600f2089c46109d1042e00490c10079041e0ef810681ff0a5451140f187b2167c1d8915925560a741a540c5801212d401e407f828a2afa03ac009012e00644bc4073944a006600485bd003201fc0398045018a04e403a81c72722335a062c0c5013203fa03fc0c50f5a0024039804500fe06642dd83e701324a9c9968293103a44ac399815702c20db417f81f080ff00240398045003216f40ab81c719ae28740d693a500fe16940e789a3135a044c4d5407f8b7a071c004804519ae4e4404e8157143a16949d281ad076a042c5f78a05140e28044fe867b098e170c1f688fc80e7031400c800900fe03c4039803d0b5e031400c89dc80e7031404c8009035a026c03940f1818a0064078407f80fe2602078c9dd039e266a062c0c5109a03c208ac5a50012142a062c0f101fe0314333410b822a335a07fc25301e300644ff40c587ce16ec17687ad001200f404d81a8815b03ac093407584920f9436282ae8033031400c880312b1007e004803d12bd006609b80c5013216ec03a816700a200641ed88030646165c43c8c2b17b2287400f875903a6260c1e48135029e226c4a18563075e02b2062c74500e902b62dd824c80eb31d403a4053813a014a043cbad00f709c44f24075801200f44b64041801200f44ae8009007a25dc2bf85a912be19dc04382b71296027446c9159015900664028c94801301ec020801900ea002434480f080830064020407b80ea1c0a020c0750a0d002603a800913ba1fbc4f4401980ea010400c870680eb01ec03a8041185e1f8c0fd872280f70104617807b055601d40e484b280f730bc341807587fa01064f080098012010451287eb1441010600487e301fe30bc02080150a0d010607f80c527a60a543f182bd0a621ab407f80c5052a00246178685262a01ec8a6809d27461f8c993867504de0af429882a702164f14020807513fd042e079873b0b8216fc39281cf13fa14f450e855109c6045a00ac01503b103fe0048c2f01e31a9c09d40e98b4a169c54440db98461c4411e40c5801230bc28340b19a6a248200ac015082d01ee50087ef145501064fc87ef13d5002603d80090fc601043fb81cf03aa26ac0958990808301044ff407b80820024187404180821fc409b8a2280830024510401f8eae2582004cc2f13fe1f8c074882913a201ec07480db0d2a1f8c29280b1105201043698009143a007c13a812b0b7a03140ea8142818b031453040e980f6046413a804113a2073c078899d19da01d69d9873b00e9031606d8657056603fc394407b80f60b1c03d8cd681870b248a4407b8b7a1f8c03d812901b60a8408580c30f064a9c99687590d62186409680c5023e))) (q (ReplayFast.packedGroup 6 0x42344b6824382f605dc0b88eb91eca05f47df423f97ae4c2a11ec05d0479085e7488e95030608fa109d09b2102060c84641dba11a076c84041b1924206c20eec22303b9054e109821681673a3c0ba8f42805b16542da80b30bb2128c2ed80e702a61404016423f9d1e41d45629078847b022c29684708477164493a422fa18a437c06a8ed8845739747a280d51e85089e4b6817b02ee3ab47ad80311afd07560ea90b48437421c06a907a819b483418e86290e5a033210bd0af2196035475e42159f8605bc75e4213842606040c38ea48427428c0c58eb0841f3f240b78ec480a31c9c02880b4826f04dc0e581d115290836732806f1cc1082610682090316062474a420da0ee3a4c0fa908e84133a3c0b1907883a73f040c58fae810f152c25c915f010e18bc242843703a617a2103c7a3041908163f68b24840703547db41ff9f5e3ee406a8e7883fb07f40c081871d5507f675c818b215507060e090cf1d82035485841fb831207d476041f9a1c6062c76341f1831207d475e41a78dde1b640d341ef9d6e07d485441c18382429c0c38ea68383062c0e041ed86a23f9a041c17b1d7d013e0278aa30cfe020a08bc11702ea05a473d4117822e3cb20f5c45b024e10f207ccad901f207a65c680fb1565079e0b3812e8287050c55141df86f6467a0eec1fd114a11220edc0d51d39076684790770306420a0ebc1831d21075676280d521a5074e30080b4839f0dec97c41cd8d22140a0e4c2f11ed5071e75481811d6d070e85990d101aa3b0a0e0ceb503023b02003c02f0066001a0ddcbc7027e2f020dbc53d094d06ce1f88bcc8357002c21241a995f21f9457b41a79d7e439456290cc82a33f447e686e71f8101ce0d380730fda05420d3cc070c122f520d2c5410a9644420cfc4df1a6a181a0c9c13f1625063622b8a0c831711445064189889e28320c3c44b1419060e2228a0c8303110c5064165885628320b1c4551419047e3228a0c821f187c08f410b821e042a089c7ad022502760a7809c81970604065407b8e0201ea080c5e702010566293863282af363400441558b2a4604018901e82a31824601414f8a6a0022050c5410b921714327406384b617e414682bf111a222c48b86d1014100e601c85350132057a02cc06300b104a60cb8199025105360bb81711e5503a602e88f924160572063c0e91419007606381330039052e2628a0c828b182c8eb414381f203ec59740b99e9e05d474d402da23606fc1fd80b9005a080a05cc67108e202e2074c0e9277a3a3c2259074803f007c21240b588fe02d4506413f8812283209ec4370bca178c21c801100260c6a09dc541001104e64b68129825227fa021c04320a641448278443173504de57f81c5158504ae28180088253072c0e8897a824f14b4210411fa4fa3b8a08ec59523024434490805b0381046e55180f9038a2b7208cc16f02ea3c9a061c0c302362e9208bc16f1ccd0456144812482271eac0028111944203fe07f87f30fda28c2087c17502de3cca085ce6d02d23a02084ca0103a2263204dcb8b01f2026a083c1071da21b8476b41078db21bb476c4103944203fc0e887f3132503fe50387e51411029605286c90dba1b8c87b40f192423fc2074d0772106111c74940e59eaa05b47d640d38ca6195c6e940d188d24d8a065c5050a5d02ee1bd8846816b02ec18580b50861031619d91c48187046c0988b0a817f006459040bb861602ec22884431d5d02ee751844b214102be49c8fed0999029688090f90dde43ba04fc55f25e9027621b8f410c6e14a204dcb8b01fa2b5a04cc3b107c1025e76481751ee5024e2da80918b26202c2e64089902e07ea043c5dd16c502168b9838e81072a8433e8acc80c71cbc56f867d161d016633c8b0c809f2a9439f8aca809704cc09a8af480730164004401f8c0a182c394400786fa24aa001c00318de0b14003808506fa08041ee801f00f60a0c117878b0669007e162820104be00e40878c6f000e000c1628085075e0eec0258087009e13740f3801e8097110426d4039800631bc1628007010a0eec1d7837d049244ec087820100c6079c025844100721c248c3830b045a48dc20a818312da49240bb8f551ece11147ad404b810e012c027801f803e03441e6401f86fa080400f835f0485007e041822d040248dc1ee801f2331021e9ea8089141900e60018c6f058a001c04283bb075e0df41008441007225b41ae832d246d018e16282728073262c0e88a05098a27f2003c2c5000631bc1ee813d0d7e0be434c8c8c8007000c0d3835f058a043c90b80630e221e2c1a44003821e0b14100800304f608ec0488c5e8007043c04882c50492021c0018281007202ea001c6750d32000c0034087858a31bc0878201049202440528c6b243a317c14281e7047e230a042c249190244f203dc601118501d658287e5160501ce5e987e517a1014e400805300e30f9438640538c6a4eaa028c06710b50116255937880830aec2c28102807b10dc31880ae80331fcc3f48b22802b153c004ca1f002a075c4b6801503aa262c00a8009007a073c00c809b1349006600a81d51316002401e811d14360104004803d077601cc00c809902ae28741978317128203cc88b910d062a156c48189f0803300540ea898b0032002407f803c80330054004803d02ae28740ea83e900e6) (q (ReplayFast.packedGroup 6 0x424c0788d7f1e35032e01a8171019503c611090450466418c37880628157009405485050156016c01a816901e201bc8bd8fbc81e300d4065d17b1f8d02ae7b1806f1ed902a602d8035004a044c0a3917b0276059c01a8d7f04e6022c00980a9011a011417a901f035e2cf405586ed041502ae7bd81691fad016e012800500b607bc0c18ac51d5100160028eb702c6434202dc13b028e12a4046805b1d6e43840ba86ed14423d8c0d792fc80b712a40468f03008a051c5628c5518a63b7472c8e870dda098402d803f1cd609b40b481a11cfe2a8c055839303cd02ae01f82630226127c0d785770a36026c163838d0dd5016e254808d158a3b7437688b508423b6c15581af05f900960b390d9004a3b3406a81872172439c089816f02ea3f3c7ba80cb0a0a00fc0738045203d009601290d902ce02ac85c8181055e051c87e805b1f9e01740be89211eea09b477b817703424264119906907e626141b18357047a04ba02dc14721fa04b40b481711eea426423d82330442016c834904b1e3a09cc14683f3036a26644cf81cf10c502ae01a911122f614147e781691ee9009686c81670156439c0c090b9006a00947e7808b1afe017c78e904b0c5605c40da909925da08cc83440258156439c0c08025217102ae0468167061642e40558fcf02fa01748bd8f75124200cc0bb8ef704da40c484c81a104c208cc0788aa2815705a40b88f75213211ec1108233045a016c8259069206202ac78e430b828e43f40b38113011a00d4942917b1afe1f0487d8fcf04e63c743da81b513590c267de817d1ec50c1e7d9817d1eb10c0e1c4838107fe04a20e3c5e900e21b2a0e1c1c3038e062c0c390a885ff18b430092cb00a645ca17ec7b518010be6562806f1cc50bae86d81631d710b9e17382eb21be1b9482f42eb8df21b8482d42e7a1ae416437490da85cb0bac17282e684a7094c13184f705890bce86a80d51d8d0bc6038914685df0fc40dd42eb85d60b9483242eb85ca43dc37490f285cf0b9c88086e520e10b9e37c86e120d90b9617282e70db21bc483942e785ca43e436f906a85cb1b6c37986ed20cd0b868fb82c485bf04ec17a42dd802a25b216dc2c321b642ac0fa8eb885ab48ec13a42c78ae215bc1634071852a01c442a42c38586060c5628eaa859304ec0a785710ade02848fb81b8858f13e48d142c58aee00061c1800085873b3c06a90ba83d704fc57841c59f6a06047e440c589fe07aa02cc0c512d9013e02c81c5009d0afe0bb8e62857b3d9c0bb908e85630ac47b342bb9f560ade0378fae856b39dc73981891cf107ee76581fb1d4d0abe86890e7030642ca033c19904e606fc033802707c624a428e422792da05dc157822685670d7c23842b19eb60abe0c18f5484773ddc1ea911483930b645a0418f831e0722004c23b001107ae0f58008805b00b400442ab9e1e0022153c613001108f611e8008810f021c0044091812200220d2c1a5001107360e68008807300e4004415582aa0022074c0e9001102860508008854b457c00442a3a20a0022093c1270011047608e8008815f02bc004409d813a0022044c0890011026604c80088127024c004409f813e0022029c053001101c603880088543180c004429f8bb6002214ec529001101e603c80088533114c0044295899a0022148c3cd00110a3e217800885171c34004402b8056002202bc057001101360268008811f023c00442899df20022143cd89001101de03b8008850b134c00442819ac6002213fc2a5001109f62a6800884f711ac004427789fa002213ad1fd001109ce9b6800884e347ac004426da3020022135c49d0011099e2d8800884cb171c00442638b8a002212fc52d0011096e2a1800884af14dc00442538b1e00220f6c813001107962da8008835f135400441858b9a00220a3c5cb0011044e2e48008821b165400440ff8b220022069c0090b2218b446d910b0d9d021600485910c5a0212064c817001100160378ac51d85000600485cb000a000401b80ff019200242a78541024a14d401b84d501a60bd4068812f19d6337c0c18ce281ff002400080050a9e15040928535006e172c1c580ff01a636540978c2119d604e4562814719c503fe00480370b9603261c58c91022500de2a580088003002400285cb00020e2c1c89377061a00242a7854117ae152c089800908f6152c29a854f09aa034c97e896d0872095c0bd80ff03da094a002c0090b960e541c58561035e443400293a70cb2043429a854b008a25b49bb8037019213540698185177a32a421c923501fd06161b5827d03c90326004854b022500de0048569071617b40df893d02c1001600485410012152c0048561221a005431f8535087200242b081af008a00142b4838b221a00dc2e58015245a06fc31f847b18b628740c2896d1eee0ffc20087a301920b5c17d8a2103fe1bb46914185830a25b407fc257000a1eac3d6816f080e345c0ff80ff21fd095e61e8c45030630e2056c577051202b212ac009000a1f8c25f42539b6630d406a8dae84a3440c004420585f6287205fc65f09b501d67d68fb703063f0200cc01900ea2c1a00cc019040a02fa0fec1fd142109360e589a484971db46394201830239d206dc2cd04020cb406d42498f4609220d4c1350352012a124ce8102e23a720fec14b144107560fe81d4848f) (ReplayFast.packedGroup 6 0x5ac10e8165019d05ae06e81f30859033e79b805701ba00dc26d80c9080600040898263002a053c4b68237043a03443d28641019e037c03e8197051209dc2518731014101f60648403006e00541688237027608fc03e40df81ba05dc0b481f31f4d01f60a78037002a02c41438f370226098c4b6807d02ce037c02b80dd02fd037e79b816b01be3dfc0bfc1f31e9a05c479740df81922f6413580df03c20c7a0b5c77704d609a20b3c0c9029e04ec8eb92850bc217743bb87a504d61dea03ec6ab00fa013c7a5416582fe3dda0acc26322f601ac00684df07aa1aba07ec1b9114e08ac0bd8e651cbe060c73040f983d20bb407e80f882a70adc03a40e580b603940b682ba829b39f40ba8f2e828304cc0d440cd819a00ba093c4df02be0cc4091c8b50f49033606680c102d605e40c38fa0821f39e40378e76819b00bc06680c102da39e40378e74805f00bc0878f5d030e3d9a011c03b094a10949ee85e10a1100864b681fd0042008a062c1a5095e0312090c577022f468c0ac87a4821f00bc17c81631eb5001600290e71d9a061c86c405b80b60ac2083c2b503a607d40b18fac81ef080473940f183ae3a3a075c187158a3f02070c0eb05d603840c38ece81d743a48698ac51d89038603782ea819b3a4c748806f1d29031626f80af83ca0612054c1d9015206040c49084815341e40379074812b03fc0c2408d857a00c402ad08f057a05c49168fc080470afc749402182ea05ec7a3401b8046006c0108153027646c407f889d0076208c0c280298f3a008e010801b00463ac475e806f1d8d008e0118163030e4352011d0e3158a432a010c01b004200a4062802305b9011e000811304c64bf401f85050956127c07b82c50bc2011c075825709d5008e08982630046059c0ba805525fa1414255849f008e0b1202acf71158a3d7a014c0150052006c010896d02f61e8c10d4029915200543d1855512d9008616e80211d8e1e8c01480211d8e051c76b8e9707e23b4400d8eb1029e1e5c3c58a1d1da6023414a81650f9a03345e78e8b043e100a014c0211d8e044c0a3826300461c2c31687a30cb63a5c09d878b02e239ec01493d1038d008600d80230c86031401081af25fa045c09d80498226098c210841f001a17842ef831909120b12010c1470042041c00d8643018a059c08982631892008c26d84ab093e11cc2bb80471cce09b423e40218036190c06281670226051c1318c490046008426d84ab093e11cc2bb8029022e011e01f80eb203e3482014d1f702b20bc2010c01b0c860314758861d0dae06bc8c392fd0e3a3a147338ed30be600a417b8b488037008c00d80f1008e098c08980211d8e3124453801512da045c02a8049035e053c09d813c80ab044c9278fed0026002c12f851d0246025480f4049828e041c5104021914e07d47e58021251624e482481210119011e078801b03e207e200dc0a90092011c057810f01c24a2c8248023029a229c49c8fcb011a0c8402a887710f6460c92681270a1e099c28c825f27da12c47818f711dea40ac180801b0bd617740f1843b05da18fa093c939011a4a2c82488a71f96015443e926b025a141420e8f7081c30384087c049216e03c60a793168153012407890b7262e299405440f18846049c005843b0bba097c20f40479c4e378430280468153095c054896c81c3181498b917d0016097c2124049809202be752814f032901260b180af00920384211802301e204b42828f6902d6229c7e140e18092058c011852301c203c410a40e1a5fa045a024c1630046043c078814d032a143c12f85210a463c0c0468fc30102354c94580490be6410c190805510ee21ec8c1924d03c64fb40a082ed1ed2038414b4195827604b621c812d086d053612b825b04fa10e4096c5dd0355043e4b6825b036d03c60898263093e094c1628519019710e421b801319e102be06588a712da3ec40b190af028e430c08982631bc2095c013893900ce3fb40578f13011a42f40da87cd135d032e45380a8818b031485b8ea5158a428a062c2f303ea060c75840ab85ca2882054cfb102de3a92051c47505e901f601b896d02f605c472d807d1e4e02ac794811301461c3c1698ca8814725b40b8817b1cb601f479380ab1e52051c79983f104c60cfc0518237029a060c16f8f2481473b7c1368403027228444c28273037e028c6bf837b070e1c5c4db407d92da05ec0b88e5b067e01845bf8f3101523ca4207892104c6051c797826d1dbe3ccc3ec87cd07e201f48378a08815325b40b8817b1cb60314054818908be0532062c061006a0312055c06f0302053411a8f24815305c4792406382e206547f7405b80b601bc0c48f5280b73d740c08f56805f08347314025804a018c01782af031201bc854402f80c6016c0128167028e02ac0c185f121c2032c8458233044208b482e904120361be41f98ffb1e2e35fc01780a91de5032e0b88177061102ae0b390c7015641fc0b88177060d02ae1198221045a415c81d900f0df20fcc2f98ffb1e2a35fc0178ef101530964819406380b600d40128167015202ac8eb91110bd6023406590d10dde018c845917b01163ef402f810f2081018e01a911105ea3c0c11082332036410482e808d21a21bbc24580631afe3c5a065c05b006a02ac888808d02ce0bd42458f030152009403780810196)))) (q (q (ReplayFast.packedGroup 6 0xe01c8003002a25b4094800d022600dc26d865f007a039c01b814f002a01840ae816107be036c494827480c3005409d8011001601a45eb863f2046015635180bc801b000c0068039028e00544b68009006e04ec02a817702f639b41778e5e80ab000c006801512da00dc00480550f2e02e4115813b016613bc50d405581fa05d40bb8216801b051c01b814f002a45ec006800f09be03a40cc8007007a46e433584db059e097201ec0010226098c0a3814f0276045c1624007806e02fa001c01512da002401b814f000601748bd806b02fa248401984df07be09b402a807b0f2e1e2c11b865f007a08940fe833501020184003818f03ee3b8203dc17700b5018600a84ca80ab00dc00a8009027602a4024803d025d01267a38f4303023d12001c049006e002405a879d0f2e031c00a896d029e04ec030802103fa0154015806d00f61aac041800303e501b600a813b02ae0a0409240618012197c05a405588e2057c14c8c08809300dc00480b50f3a07543cb81c100361ed409580c7007206ca01ec78b0f2e081c26b821903bd00ee32f81fc806b043c73a402981d63ee40b18fb6803f063c6bb400980fa00e401b801502760024022804704da007c09c40238002044c13184df084a10842f0849f0a11007e00480010226098c0a3807d006e053c09d801f07be06fc13a80230092127c09040238002044c1318037027622748d8849f168a15dc08091f6803f00241318037029e005409d801f0052227200fc015006e0024131801f006a1aa200fc009028e00dc09d8f03029e00541208245003e008c139847126c2048a011c147006e04ec07a87a5168a22d200fc29b011d002600a814f003e00240f28023005311c40de81bf07c62d12011c13b002a053c01b807d003e00240f2802304aa3c0c01c8425222210842ee828f005200ec49e82930176072201dc08b04820914108829b05a900a607f85e103ca129425883fb23ee13ac1f180d90379002600f81e5004600dc09d8008804700dc09d879d012a46c2004c009006a0f7c13a8f030cd22d12004d11108420a4414f8008803f04ec01b8061007610942f09111116a227408680790542095403e803d029e005400f81ed04ca0294009806d011600a40119023129a288401b80150276069c4b6842d0dba0152011c03d006e04ec01d889d116a00540a7807d04aa0a8421285e1014a01b4009810d094a008c05680cd12d9029601d810d203e13ac258401f827600dc030803b084a177c2ee9111113a043403c815b0072007c3658111014a288200fc03b084a177c2ee9111113a007c0588720807700ec01f826c81630b3436a4061802a018200cc24f02660062044c197033204e203ec015032e0664030c039027100f60a7813b006e04b201cc037029e04ec044812d0162018401c807d006e00f408340b1811202660a79318807b0224030803900fa00540a7896d006e04ec01e807702ae1e5c104816d02e602640608e5f0312399204cc63f087100f601c8287002a053c4b68a1d05f600dc0a78089019204ec0ee803c811309c416b80c900c200e4143807d002a053c4b68037027602c40ea80b50f2e1e2c03b80570386287404480c50282026423340c5818a3eb41018e76818b03dc0c3818b1f55022606380c1011203140bc80f6811305cc04440b184e20b5c064806100720a1c03e8015029e25b401b813b1e0602c43cb878b1152081c03b8057051203040828a1d025e03140a083d5066d031679381871cb502c601b813b1e060324030803900fa00540a7896d019a00fc8c484250f4a02c404c834704d102c60929201075a21aa044c51302da3982043c08701123f147948fad01023f1c39684ef01c5022609781811e49021e0978f2680df07147df406184e2021c01b801500fa053c09d82d7059608dc030806f02ce0344044406f821a05fa030c037002a08a411b82cb05ae021c01c828700fa03240a7896d02760eb450e80b1021a09dc1a381b11ad615cc51082fb03e6018406e815100ea01bc7dd40b1829e00dc00a8237027608fc068803900fa00544b6803702760de48eb805b015205b40728075011b06240c08fb8810f032401c808681130494097805a810f100c10e8164807301f40648015029e25b401b813b0072021c04481250162079413f83d90806061479b83ff01fe07f41be806b05ea352411b80a9044e0232058c4df22f5021e00a803900fa032401b814f0276027c79b8089024a008407f818503ca057c2058f77075e067c04380c5097501f60648403059601f204dc09b01f219f40a1407d802a01f401c813b011204940a78037019202c4453840312da033c9b0821f0f4a037c09388b5168a09fa06fc03701fa05dc0ba80f10471033e064840305a2005403e803902760224092814f006e02c479b80010226098c4b680cf01be137c0af840b04761e2c120828510e203f400d811b013619f407c40df833209fc1ec848701b20fec2bb93890475033e79b803709b50226064814f002a02241e5815e8163100c165815880fb032460f80371e6e136c089801512da04ec067807d068e0ff4135876f123a0494965877719120ebc0dc91d7016212f203ec0cf0f0201dc01b80c908063cdc089801512da04ec0b58229043a35ac0b280df00fa05fe14483b10c7e06c2067c0c908063cdc00a896d00ae) (q (ReplayFast.packedGroup 6 0xba400181af020200840538011053a051c01c813927420442015c237044a035c156402182be01340b0400f800e000c00a80390042003c0158485007625b44ff81d1131500ee13d837d1a9900660a78037000e4c5c0a38009049205ec0ed400f829e00dc0038001002a04ec2b6857123ee13ac050800f0026022c00c4021829e00dc0018007000200e400a813b09460084015c26301fe00ea008c003000e06bc13180ff0072005431680110d961214015803b81120b12015c00301fe002401b8007035e0bfc31680110d96121425e9147029e000400a813b004315c48fb84eb0142004c4908019837225b2008c0370006001c0d782ff0cb618b43c58263028e03fc004814f002a04ec029828b00e225b43678389090a4f4425e82c909d6004c4904007802a25b400180ff000e1e740a78011002a0064057815e803b195432d8dd303ca066407f80ef01da31e46a64019805600dc004814f000e4c5c3ce8011003207543c58797000603fc32f865b0caa007419e8565030900760038797000600e42f481cd022100660038003001200dc0a7801500ba45ec035892109be0f7c112865b0caa0a9412585748023053c01b8007262e002400a813b0022007400f8019007605a402440198012001c0088037002a197c001878b0f3a196c01080850276007400f8225067208c40a78a1d262e1e5c00c808702da04d4030803d1eb6144c7b6403d83022ec47b08f650f9a3d8a00cc009000e004401b80150cbe000c3c5879d0cb60084042813b003a007c1128237029e4c5c3cb803905320a0406b80b7055a006415c803c8043014c0698294803f18fc985401d800e1e2c0088037002a089419c86550cb6197c1188237029e4c5c3ce87970006002401c813b08ca081c3a68d2b1afe08fc14582a9032e0edc04282e30bd210a415c804302e200f200cc16d003200747bc4011829e00dc0039317001203140b880c6800f002401b8007016a229c083801f05b9001e16e8007001200dc0a780d1001a02a40be807a800f00544b68009006e053c06881710151000e0048037029e00544b6800300aa004400381130042034400fc1710411001e003826300be000c00a896d007200dc0a7813b025204f2003c003006e053c7a08069003e017c02a8011006e053c0018223002a25b4004813b000e012c0cc81e50279012e10481730672030c025814b143a3a8409981928097012c5d98131163d01a60f680af00aa004401b814f000600544b68f4104460ce41024019803201ca02fc0370002095202ac037114e000a010c037029e000c89f82c1002a04ec086811317ae197c0104011829e004401b93170005007e04c80028023000c00a896d001200dc0a7813b000e041c0a3826302260004181813c800f000c0a780d08007002401c80370006001c008878b0f3a007c062806f00760fc411b80551f5a3e5c7d986fd0cbe089419c8f91063a2e5a02ac0370022001c0018009003e1e74037803b07e200e401b813b037500f67cd8f9903023e5a01dcfa31f4206047cf401f8022001c001801512da00e40a7805500be00ec00f81370f3a1e2c3cb8009006e04cc09a806100da074454d8a8d00560ce401e8a9c803f00ec02f80110f16000c00a896d001204ec0348061003e13ec0924069829e287201dc14f0076287201ec7e900d100ee00a896d006e04ec0998135007a007c0f58b12803f004401b8009002a25b4003878b0076024c00f403b818e070c0b9851300763ab200fc011060a00544b6813500be1e743cb8007000600dc09d82310cbe08fc0fe8b79087e020400f8b6f16e21f945c5403d802a25b4099805500221e743c58797000e000c004833902920a8c01e81e5084d00f63ce801512da00dc0a7813b162604fc01e806880bf0154008879d0f161e5c0038003002a25b40048037029e04ec14c826f143a04cc589805f027e030c01e833900d308940ea405f80221e740038299027600544b6814f143a04cc589879704de1e2c0018009006e01a40618b0f0b0a017a034c0090f16053c50e879d053204ec0998b13026a00dc2c1805f15e50186030851320ea05b47a94061a0fe05b47ac405f89c6190c19c814900be13cc47488d3044a031c0e181730a26063202fc0f304a10156008879d000e00544b68039029e015414c8a1d02662bf202ac015006e00244b68003000e00443cb879d00aa017c3cb8009007200dc00a813b01e605b403f8b79018d017e4b681e5033205c412a809f037e031c0248115046234aa02ac0110f3a1e2c3cb8007000600544b68009007200dc09d8055026609e45898a8f15f600ac0a484e301f606442c5813f160e0a8c27987a90b562c1447188eb0756214442f81710346123c83b4055802a25b401c814f026d00f60618b0f00561fa4588400d80ea02340064011800e00dc00480a9000600544b68039027605c403a81fd03da01bc1f881bb001b054c7d54007800e000c0048037001a00f40088f9f03063e92008c03d001a001c01b84db002a25b4004816902de0154008821680ab3d240c18f42802300dc00a813b002100f60068007006e136c001801512da002409d90851f4241d40fa81691d2200447a2400d802a00dc0048003028e001c006803180720fc44ff401188f608fc01880110026017c31f805502a900364b68213048e05c47da81831fa1) (ReplayFast.packedGroup 5 0x11400a80030f461e6c095814f143a006c1368021004604e44b6836706b61e3c02b87a10216007c1418f01144246a40f986ed012d007e09c801f184e013a00fc1af1442050404d86ed1e550076008811300061e3c3d18037029e005400f8a1d05a609b4128896d004a00b4415801c805b0dec1318003029e0054032893d06be00b4153401f802a25b400880030f361e3c3d18037029e005409d8025003e04e42a9835f143a0424019803101f626543ae8982806300c406a8ac51ead00ce0198f5d1cc207d47a9403382ea3ad42778e9e803f0dc4001401d803a046400f81691cc100c673281831cbd0086001814f002a06640cb813912da0d6c0af91c48023000c3d187a1006e005400882db029e1e6c0368a1d0f1e04ec1b5835f0c7e25b49638025003a007c0b781351d6a27dc4f989db0f6a118a00fcfb91cea07d47d5401d8a2607fc56281831ce5004623c8046801f000c01b801502760dac00f40098226098c238815f084a10840cc85e1093e0b82003c003006e053c1af806a800700e44ff8003000e06bc51082dd00121ac40a384c10276074450d898b274206b451189bd0fe60102004c01512da00e40048a2513fe0cac12640098072001c00181af006e00745108011001e098c0a38009002a1f2c0f989ff039607443f689a51316029c01082c2803b00dc0038147027600540a78039000600ac00481af001e007416e8033006242143708a20806300540a78037000e051c001813b007200ac16e80310067090c846402182fa047200ec021003900ae000826301fe229c0338439086e04e4009800b0bca065c80f84eb09460b12010d0d703ea429200ec01d0042435c759908907e200ac7dd817d22f63d8401981771ffe405a015d0d702e22a0c173811f043a018c81f40218446034445384371d1a3a6473e861707e2018a00ed0df01a23b62008c00f000e051c0048037002200c487c81832189004684b818320f9003e01c8007000606bc00a87970f16004414e800f005600740f980211d320fc45348bcf179605dc3f28e6900da2f32010c0150072001c00181af0f16004414e800f03e600ac0a78037262e0024010908902f625b2010c0d520fa0fc40bd8a68803b00840078037002a097400e82728057003c3c58011053a053c01b8003000e4c5c50e81af028e00240f990df045e00747ea8513220d0076010800f000600dc0a7801504ba00740744021801e1e2c008829d0006001c01c8147002a00660d78139274206b416c82b9022207cc839400f8f1600440a78037000e1e5c1318015001e0ba40808021014e00ac01d801905b900ee0038263002a053c3cb878b001e))) (q (ReplayFast.packedGroup 4 0xc3d0879b002a04ec04e8439004e09cc00f836706b601dc16b863f143a0504085401f80061e3c0a780150276287409c82fb06aa166c31f8250803b000400187a3006e005400c810702de25b200cc00100061e8c05a8037114d005e11981450e51004e001814f002a0aca008c003029e00544154009805200d2000c009006e053c21c813b002a002c009811304c6000400180d10022032c00b82c50946407c5eb8019003628743cd812b035e3fb404e88a700ce1e84015896d06b6042c0a0814d0db6082a00bc13b001200dc0a78439002a03440cb8016803304ec00a814f006e098c08980010012034400884390016004c06584ad0942407c162801797ae0082008c439001604f40ce8197033601645eb80168013044c00187a10f1e00dc00a80090466003c1b8801102720b4c1368251195224841bd837f035e28cc14580dd0031004601b80150012001c13180a704ba09ca004c015002200744b6801f0046000c2a9813b006e1e6c254812b04c61e840a78015004a0d7c0044025808a09b405382730216040c0d78b450841008e0018037029e005409d835b00120a1a00fc13b006e011413684a90036053c50e80030f3604ac78180210f421e3c3d18015004604e44b6836706b6015c085801f075e009405d8d94804b00dc09d8f030952) (q (ReplayFast.packedGroup 3 0x6140f2801100164444095801b025a28740708005001205bc09985131d6a1ed458c400b801600fc21c800f805e05a4004400d800e000400187a10f4604ec119814523ae028c00b80ff00f2253405540078002000c3d18037029e005400c800f000e25b4068800d02d2016a00cc01512da000c3d1879b000200dc00e81fb0032041c0a7813b003e0d9c1ad8077050e2874099813516262bdc3a08ae6803f000c3d18001006e0064083814f016a088c010801f0871008600c80210002000c3d087a3006e053c0f28553053206f4048818500a203fc08181fd041d008601b800300021e8c05a8019020e0b7401b814f0446) (ReplayFast.packedGroup 1 0x2a25b4003800100061e8c01b814f0276003400284a7084246f4009800e800b003400380370002000c3d0879b0f1e1e8c0a7813b01fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40875 : (runProg 6 (evenMask 217) (s40875,get4 s40875 0) p40875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h80 h84 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s40875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3296 124),Z7516,(R u1 Z3 1)⟩,⟨(R u84 Z967 84),(R (R Z4852 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1656 u80 80),(R (R Z5833 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3527,Z7696,Z176⟩,⟨Z1143,Z5028,Z1143,Z1143⟩,⟨(R u45 Z1879 45),Z6078,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6778,Z2754,Z2754⟩⟩,⟨⟨Z482,Z3763,Z7845,Z482⟩,⟨Z1345,Z5263,Z1345,Z1345⟩,⟨(R u108 Z2175 108),Z6232,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2867,Z7083,Z2867,Z2867⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4755 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1487 93),Z5613,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6444,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7309,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7541,(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1760 u97 97),Z5964,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2586 49),Z6624,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z256,Z3581,Z7735,Z256⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨Z1953,Z6114,Z1953,Z1953⟩,⟨Z2777,Z6840,Z2777,Z2777⟩⟩,⟨⟨Z506,Z3825,Z506,Z506⟩,⟨Z1380,Z5308,Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z6274,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2887,Z7174,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4774 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1504 29),Z5671,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6482,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7344,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,Z7603,(R u65 Z71 65)⟩,⟨(R u84 Z1039 84),Z4926,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨Z298,Z3641,Z7761,Z298⟩,⟨(R (R Z1226 u8 8) u20 20),Z5141,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨Z2818,Z6860,Z2818,Z2818⟩⟩,⟨⟨Z536,Z3873,Z536,Z536⟩,⟨Z1414,Z5464,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6366,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4809 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z5717 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u16 Z2455 16),Z6518,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3205,Z7371,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7662,(R u65 Z118 65)⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨(R u108 Z1849 108),Z6036,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2673 84),Z6755,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z406,Z3696,Z7796,Z406⟩,⟨(R u93 Z1286 93),Z5218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u72 72),Z6198,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2845,Z6909,Z2845,Z2845⟩⟩,⟨⟨Z562,(R (R Z4737 u8 8) u72 72),Z562,Z562⟩,⟨(R u124 Z1449 124),Z5531,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),Z7261,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),Z5752,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,Z7493,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u124 Z3301 124),Z7523,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z971 84),(R (R Z4858 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1723,Z5864,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3542,Z7701,(R u84 Z187 84)⟩,⟨Z1147,Z5046,Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u103 103),Z6086,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2760,Z6809,Z2760,Z2760⟩⟩,⟨⟨Z488,Z3774,Z488,Z488⟩,⟨Z1350,Z5278,Z1350,Z1350⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨Z2871,Z7087,Z2871,Z2871⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4759 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1491 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6454,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3085 124),Z7314,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7545,(R u1 Z43 1)⟩,⟨(R u84 Z1027 84),(R (R Z4887 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3589,Z7739,(R Z270 u8 8)⟩,⟨Z1195,(R (R Z5107 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨Z2783,Z6846,Z2783,Z2783⟩⟩,⟨⟨Z510,Z3843,Z510,Z510⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨Z2892,Z7180,Z2892,Z2892⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4779 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1509 29),Z5679,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6490,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7352,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,Z7618,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6012,Z1824,Z1824⟩,⟨(R (R Z2650 u20 20) u60 60),Z6688,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3647,Z7770,(R Z321 u8 8)⟩,⟨Z1231,Z5148,Z1231,Z1231⟩,⟨Z2047,Z6168,Z2047,Z2047⟩,⟨Z2831,Z6870,Z2831,Z2831⟩⟩,⟨⟨Z544,Z3877,Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),Z5479,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6378,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z2973 124),Z7242,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4814 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1564 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),Z6528,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3209,Z7376,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7676,(R u65 Z128 65)⟩,⟨Z1120,(R (R Z5004 u39 39) u103 103),Z1120,Z1120⟩,⟨(R u108 Z1853 108),Z6048,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2708 113),Z6760,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,Z7807,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6210,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2849,Z6950,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4741 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1453 84),Z5591,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3026 124),Z7267,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4837 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,(R (R Z5792 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6560,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3268,Z7502,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,Z7531,(R u65 Z24 65)⟩,⟨(R Z988 u81 81),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1734 u33 33),Z5907,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3550,Z7709,(R u65 Z221 65)⟩,⟨Z1158,Z5064,Z1158,Z1158⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨Z2768,Z6830,Z2768,Z2768⟩⟩,⟨⟨Z496,Z3797,Z496,Z496⟩,⟨Z1356,Z5284,Z1356,Z1356⟩,⟨Z2203,Z6254,Z2203,Z2203⟩,⟨Z2876,Z7093,Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4764 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5649,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6462,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3089 124),Z7322,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z7555,(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5984,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z6666,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3613,Z7745,Z290⟩,⟨Z1199,Z5123,Z1199,Z1199⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨Z2787,Z6851,Z2787,Z2787⟩⟩,⟨⟨Z518,Z3852,Z518,Z518⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6350,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u113 Z2927 113),Z7186,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z722,(R (R Z4799 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6498,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7357,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,Z7634,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4979,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨(R (R Z2654 u20 20) u60 60),Z6700,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z340,Z3653,Z7774,Z340⟩,⟨(R u84 Z1238 84),(R (R Z5168 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6180,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),Z6874,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,⟨(R u84 Z1441 84),Z5504,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6386,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z2984 124),Z7247,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1568 29),Z5739,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z6532,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3235,Z7387,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7681,Z141⟩,⟨Z1132,Z5008,Z1132,Z1132⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6768,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3719,Z7816,Z455⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨(R Z2157 u44 44),Z6218,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2853,Z6999,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4745 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5597,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3031 124),Z7278,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z926,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z926,Z926⟩,⟨(R u16 Z1625 16),Z5801,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2525 49),Z6568,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3278,Z7507,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3314,Z7536,Z35⟩,⟨(R u84 Z1019 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1749,Z5956,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6616,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z7721,(R u65 Z233 65)⟩,⟨Z1172,Z5069,Z1172,Z1172⟩,⟨Z1947,Z6102,Z1947,Z1947⟩,⟨Z2773,Z6835,Z2773,Z2773⟩⟩,⟨⟨Z500,Z3813,Z500,Z500⟩,⟨Z1360,(R (R Z5290 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u108 Z2217 108),Z6262,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2881,Z7147,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4770 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5661,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6474,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3093 124),Z7334,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z7576,(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),Z4912,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5992,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3632,Z7757,(R Z294 u72 72)⟩,⟨Z1210,Z5132,Z1210,Z1210⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R Z2811 u39 39),Z6855,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z528,Z3857,Z528,Z528⟩,⟨Z1410,Z5448,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6358,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨Z768,(R (R Z4803 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1533 93),Z5704,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6510,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3181,Z7364,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,Z7654,(R u1 Z104 1)⟩,⟨Z1107,Z4985,Z1107,Z1107⟩,⟨Z1845,Z6028,Z1845,Z1845⟩,⟨(R u84 Z2667 84),Z6729,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,Z7785,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),Z5176,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6188,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2841,Z6880,Z2841,Z2841⟩⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,⟨Z1445,(R (R Z5524 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6396,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z7255,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4825 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1582 93),Z5745,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),Z6540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3258,Z7489,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3501,Z7691,(R Z165 u20 20)⟩,⟨Z1137,Z5017,Z1137,Z1137⟩,⟨(R u108 Z1861 108),Z6066,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2743,Z6773,Z2743,Z2743⟩⟩,⟨⟨Z471,Z3756,Z7839,Z471⟩,⟨Z1330,Z5257,Z1330,Z1330⟩,⟨(R u108 Z2165 108),Z6226,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2858,Z7029,Z2858,Z2858⟩⟩,⟨⟨Z579,(R (R Z4750 u8 8) u72 72),Z579,Z579⟩,⟨(R u29 Z1483 29),Z5607,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨(R u124 Z3035 124),Z7289,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z4848 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1650,(R (R Z5819 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3291 124),Z7511,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3297 124),Z7517,(R u1 Z4 1)⟩,⟨(R u84 Z968 84),(R (R Z4854 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1657 u80 80),Z5858,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3528,Z7697,(R u84 Z177 84)⟩,⟨Z1144,(R (R Z5032 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u45 Z1880 45),Z6080,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2755,Z6798,Z2755,Z2755⟩⟩,⟨⟨Z483,Z3765,Z7846,Z483⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨(R u108 Z2176 108),Z6238,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2868,Z7084,Z2868,Z2868⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4756 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1488 93),Z5618,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6448,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3082 124),Z7310,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z7542,(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1761 u97 97),Z5966,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2587 49),Z6628,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3582,Z7736,Z267⟩,⟨Z1192,(R (R Z5094 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨Z2778,Z6842,Z2778,Z2778⟩⟩,⟨⟨Z507,Z3826,Z507,Z507⟩,⟨Z1383,Z5309,Z1383,Z1383⟩,⟨(R u108 Z2224 108),Z6276,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2888,Z7177,Z2888,Z2888⟩⟩,⟨⟨Z696,(R (R Z4775 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6484,Z2382,Z2382⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7345,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3375,Z7607,Z87⟩,⟨(R u84 Z1040 84),Z4928,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨Z2628,Z6683,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u72 72),Z3642,Z7762,(R Z299 u72 72)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5142,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2041,Z6158,Z2041,Z2041⟩,⟨Z2820,Z6861,Z2820,Z2820⟩⟩,⟨⟨Z537,Z3874,Z537,Z537⟩,⟨Z1416,(R (R Z5465 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u108 Z2281 108),Z6368,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z2967 u60 60),Z7238,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z776,(R (R Z4811 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1554 29),Z5723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u44 44),Z6520,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3206,Z7372,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7665,(R u65 Z125 65)⟩,⟨Z1116,Z4998,Z1116,Z1116⟩,⟨Z1850,Z6038,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6756,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,Z7803,(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6200,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6946,Z2846,Z2846⟩⟩,⟨⟨Z563,(R (R Z4738 u8 8) u72 72),Z563,Z563⟩,⟨(R u84 Z1450 84),Z5550,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3022 u60 60),Z7263,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4831 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,Z7495,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3302 124),Z7525,(R u65 Z19 65)⟩,⟨(R u84 Z972 84),(R (R Z4859 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1729,Z5865,Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6598,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3545,Z7703,(R Z189 u72 72)⟩,⟨Z1148,Z5053,Z1148,Z1148⟩,⟨Z1924,Z6088,Z1924,Z1924⟩,⟨Z2762,Z6813,Z2762,Z2762⟩⟩,⟨⟨Z489,Z3793,Z489,Z489⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨Z2182,Z6246,Z2182,Z2182⟩,⟨Z2872,Z7089,Z2872,Z2872⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1492 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6456,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7317,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z7552,(R u1 Z44 1)⟩,⟨(R u84 Z1028 84),(R (R Z4888 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1774,Z5978,Z1774,Z1774⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3591,Z7740,(R Z273 u8 8)⟩,⟨Z1196,Z5115,Z1196,Z1196⟩,⟨Z1963,Z6128,Z1963,Z1963⟩,⟨Z2784,Z6847,Z2784,Z2784⟩⟩,⟨⟨Z511,Z3847,Z511,Z511⟩,⟨Z1400,Z5433,Z1400,Z1400⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨Z2893,Z7182,Z2893,Z2893⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4780 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),Z6492,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7353,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,Z7621,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6014,Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z6692,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3649,Z7771,(R (R Z322 u8 8) u39 39)⟩,⟨(R u84 Z1232 84),Z5161,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6170,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2834 u103 103),Z6871,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z545,Z3878,Z545,Z545⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5481 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6380,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z2976 124),Z7243,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4815 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1565 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2478 108),Z6529,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,Z7677,(R u65 Z129 65)⟩,⟨Z1122,Z5005,Z1122,Z1122⟩,⟨Z1854,Z6050,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6762,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3715,Z7810,(R u65 Z441 65)⟩,⟨(R Z1304 u81 81),(R (R Z5239 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2133 u97 97),Z6212,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2850,Z6951,Z2850,Z2850⟩⟩,⟨⟨Z567,(R (R Z4742 u8 8) u72 72),Z567,Z567⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5592,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2321 109),Z6418,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3028 124),Z7269,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4838 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u16 Z1616 16),(R (R Z5794 u39 39) u103 103),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2522,Z6562,Z2522,Z2522⟩,⟨Z3272,Z7503,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3307 124),Z7533,(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1735 u33 33),Z5935,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),Z6610,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,Z7710,(R u65 Z226 65)⟩,⟨Z1160,(R (R Z5065 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨Z2770,Z6831,Z2770,Z2770⟩⟩,⟨⟨Z497,Z3799,Z497,Z497⟩,⟨Z1357,(R (R Z5285 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2209,Z6256,Z2209,Z2209⟩,⟨Z2877,Z7132,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4766 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5653,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6464,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7323,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7556,(R u65 Z64 65)⟩,⟨(R u84 Z1032 84),Z4904,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1789 u33 33),Z5986,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3615,Z7746,Z291⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨Z2792,Z6852,Z2792,Z2792⟩⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,⟨Z1407,Z5439,Z1407,Z1407⟩,⟨(R u108 Z2272 108),Z6352,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u113 Z2928 113),Z7187,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4800 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1530 93),Z5694,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6500,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3158,Z7360,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,Z7635,(R u1 Z101 1)⟩,⟨(R Z1091 u81 81),Z4980,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨(R u124 Z2659 124),Z6704,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z343,Z3656,Z7775,Z343⟩,⟨(R u84 Z1240 84),(R (R Z5170 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2067,Z6182,Z2067,Z2067⟩,⟨(R Z2838 u103 103),Z6875,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,⟨Z1442,Z5521,Z1442,Z1442⟩,⟨(R u108 Z2290 108),Z6390,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z2985 124),Z7248,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4819 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1569 29),Z5741,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),Z6534,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3237,Z7390,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3496,Z7684,(R (R Z162 u8 8) u20 20)⟩,⟨Z1133,Z5010,Z1133,Z1133⟩,⟨(R u108 Z1858 108),Z6058,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2731,Z6769,Z2731,Z2731⟩⟩,⟨⟨Z459,Z3722,Z7833,Z459⟩,⟨Z1322,(R (R Z5250 u39 39) u103 103),Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z6220,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2855,Z7007,Z2855,Z2855⟩⟩,⟨⟨Z573,(R (R Z4746 u8 8) u72 72),Z573,Z573⟩,⟨(R u124 Z1458 124),Z5601,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3032 124),Z7279,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4842 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u16 Z1626 16),Z5806,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2526 49),Z6570,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3279,Z7508,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3317,Z7537,(R u1 Z36 1)⟩,⟨(R u84 Z1020 84),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u49 Z2577 49),Z6618,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3574,Z7722,Z244⟩,⟨Z1180,Z5071,Z1180,Z1180⟩,⟨Z1948,Z6104,Z1948,Z1948⟩,⟨Z2774,Z6836,Z2774,Z2774⟩⟩,⟨⟨Z502,Z3816,Z502,Z502⟩,⟨Z1368,(R (R Z5291 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u108 Z2219 108),Z6264,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2882,Z7150,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4771 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6476,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7335,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z7595,(R u65 Z68 65)⟩,⟨(R u84 Z1036 84),(R (R Z4913 u39 39) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5994,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z6678,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3633,Z7758,(R Z295 u72 72)⟩,⟨Z1216,Z5138,Z1216,Z1216⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R Z2812 u39 39),Z6857,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨(R u108 Z2277 108),Z6360,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4804 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5707,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3182,Z7366,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3428,Z7656,(R u65 Z115 65)⟩,⟨Z1108,Z4987,Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z6030,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6748,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3689,Z7786,(R (R Z350 u72 72) u103 103)⟩,⟨Z1254,Z5188,Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z6192,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2842,Z6881,Z2842,Z2842⟩⟩,⟨⟨Z559,(R (R Z4733 u8 8) u72 72),Z559,Z559⟩,⟨(R u124 Z1446 124),Z5526,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6400,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3015,Z7257,Z3015,Z3015⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4826 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1583 93),Z5746,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6546,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3259,Z7490,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3503,Z7692,(R (R Z166 u8 8) u20 20)⟩,⟨Z1138,(R (R Z5021 u39 39) u103 103),Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z6068,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2748,Z6774,Z2748,Z2748⟩⟩,⟨⟨Z472,Z3758,Z7840,Z472⟩,⟨Z1336,Z5259,Z1336,Z1336⟩,⟨(R u108 Z2166 108),Z6228,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2859,Z7039,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4751 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),Z5608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6438,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z7292,Z3051,Z3051⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z4849 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z5821 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z6582,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3292,Z7512,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3299,Z7520,(R u1 Z5 1)⟩,⟨(R u84 Z969 84),(R (R Z4855 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1658 u80 80),Z5859,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3531,Z7699,(R u84 Z181 84)⟩,⟨Z1145,(R (R Z5034 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z6082,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6801,Z2757,Z2757⟩⟩,⟨⟨Z485,Z3767,Z7848,Z485⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u108 Z2177 108),Z6240,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2869,Z7085,Z2869,Z2869⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4757 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1489 93),Z5621,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6450,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3083 124),Z7311,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,Z7543,(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1762 u97 97),Z5968,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3585,Z7737,(R Z268 u8 8)⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨Z2781,Z6843,Z2781,Z2781⟩⟩,⟨⟨Z508,Z3827,Z508,Z508⟩,⟨Z1386,Z5312,Z1386,Z1386⟩,⟨(R u108 Z2225 108),Z6278,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2889,Z7178,Z2889,Z2889⟩⟩,⟨⟨Z714,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z714,Z714⟩,⟨(R u29 Z1507 29),Z5674,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6486,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3100 124),Z7347,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7610,Z88⟩,⟨(R u84 Z1041 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨Z2634,Z6684,Z2634,Z2634⟩⟩,⟨⟨Z300,Z3644,Z7765,Z300⟩,⟨(R u84 Z1228 84),Z5143,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2042,Z6162,Z2042,Z2042⟩,⟨Z2822,Z6862,Z2822,Z2822⟩⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,⟨Z1425,Z5474,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6370,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z2968 u60 60),Z7239,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4812 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2466 108),Z6522,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3207,Z7374,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,Z7673,(R u65 Z126 65)⟩,⟨Z1117,Z5002,Z1117,Z1117⟩,⟨Z1851,Z6040,Z1851,Z1851⟩,⟨Z2681,Z6758,Z2681,Z2681⟩⟩,⟨⟨Z429,Z3708,Z7804,Z429⟩,⟨(R u93 Z1292 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6202,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z6947,Z2847,Z2847⟩⟩,⟨⟨Z564,(R (R Z4739 u8 8) u72 72),Z564,Z564⟩,⟨Z1451,(R (R Z5560 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3023 u60 60),Z7264,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4834 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3266,Z7500,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3303 124),Z7528,(R u65 Z20 65)⟩,⟨Z979,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),Z979,Z979⟩,⟨Z1730,Z5868,Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6600,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3546,Z7704,Z194⟩,⟨Z1154,Z5061,Z1154,Z1154⟩,⟨Z1925,Z6090,Z1925,Z1925⟩,⟨Z2763,Z6814,Z2763,Z2763⟩⟩,⟨⟨Z491,Z3794,Z491,Z491⟩,⟨Z1354,Z5281,Z1354,Z1354⟩,⟨Z2187,Z6248,Z2187,Z2187⟩,⟨Z2873,Z7091,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4761 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5636,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6458,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3087 124),Z7318,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,Z7553,(R u1 Z45 1)⟩,⟨(R u84 Z1029 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5980,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z6662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3594,Z7742,Z281⟩,⟨Z1197,Z5118,Z1197,Z1197⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨Z2785,Z6848,Z2785,Z2785⟩⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨Z1402,Z5434,Z1402,Z1402⟩,⟨(R u108 Z2269 108),Z6288,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2895 49),Z7183,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4782 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6494,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3386,Z7625,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z6016,Z1828,Z1828⟩,⟨(R (R Z2652 u20 20) u60 60),Z6694,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3651,Z7772,(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 Z1234 84),Z5163,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6172,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,Z6872,Z2835,Z2835⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5484 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2286 108),Z6382,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z2978,Z7244,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4816 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1566 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),Z6530,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3216,Z7384,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7678,(R u65 Z130 65)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨(R u108 Z1855 108),Z6052,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2714 113),Z6763,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,Z7811,(R u65 Z446 65)⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨Z2851,Z6953,Z2851,Z2851⟩⟩,⟨⟨Z568,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z568,Z568⟩,⟨(R u124 Z1455 124),Z5594,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3029 124),Z7270,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4839 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1623 16),(R (R Z5795 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3273,Z7504,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3308 124),Z7534,(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z4872 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1736 u33 33),Z5939,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2574,Z6612,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7711,(R u65 Z227 65)⟩,⟨Z1165,Z5067,Z1165,Z1165⟩,⟨Z1940,Z6098,Z1940,Z1940⟩,⟨Z2771,Z6833,Z2771,Z2771⟩⟩,⟨⟨Z498,Z3800,Z498,Z498⟩,⟨Z1358,(R (R Z5286 u39 39) u103 103),Z1358,Z1358⟩,⟨(R Z2211 u44 44),Z6258,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2878,Z7135,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4767 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6470,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3091 124),Z7332,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7559,(R u65 Z65 65)⟩,⟨(R u84 Z1033 84),Z4910,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5988,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z6672,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3619,Z7747,Z292⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨Z1971,Z6138,Z1971,Z1971⟩,⟨Z2796,Z6853,Z2796,Z2796⟩⟩,⟨⟨Z522,Z3855,Z522,Z522⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6354,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u113 Z2933 113),Z7202,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4801 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1531 93),Z5696,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6502,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3169,Z7361,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z7641,(R u1 Z102 1)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6708,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,Z7782,(R Z347 u72 72)⟩,⟨Z1242,(R (R Z5171 u39 39) u103 103),Z1242,Z1242⟩,⟨Z2070,Z6184,Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z6876,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,⟨(R u124 Z1443 124),Z5522,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z6392,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2987 124),Z7249,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4822 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),Z5742,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6536,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3242,Z7394,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3498,Z7688,(R Z163 u8 8)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z6062,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2734,Z6770,Z2734,Z2734⟩⟩,⟨⟨Z460,Z3733,Z7835,Z460⟩,⟨Z1323,Z5254,Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z6222,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2856,Z7022,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4747 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5604,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3033 124),Z7281,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z936,(R (R Z4845 u8 8) u72 72),Z936,Z936⟩,⟨Z1628,Z5812,Z1628,Z1628⟩,⟨(R u49 Z2527 49),Z6572,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3280,Z7509,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3318,Z7538,(R u1 Z37 1)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6620,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3575,Z7725,Z247⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨Z1950,Z6106,Z1950,Z1950⟩,⟨Z2775,Z6838,Z2775,Z2775⟩⟩,⟨⟨Z503,Z3818,Z503,Z503⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨(R u108 Z2220 108),Z6270,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2885,Z7161,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4772 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6478,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7341,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z7599,(R u65 Z69 65)⟩,⟨(R u84 Z1037 84),Z4916,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1815 u97 97),Z5996,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3635,Z7759,(R Z296 u72 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5139,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨Z2815,Z6858,Z2815,Z2815⟩⟩,⟨⟨Z533,Z3866,Z533,Z533⟩,⟨Z1412,Z5460,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6362,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z2952,Z7206,Z2952,Z2952⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6514,Z2435,Z2435⟩,⟨Z3183,Z7368,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z7658,(R u65 Z116 65)⟩,⟨Z1111,Z4989,Z1111,Z1111⟩,⟨Z1847,Z6032,Z1847,Z1847⟩,⟨(R u124 Z2671 124),Z6753,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3690,Z7789,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6194,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2843,Z6883,Z2843,Z2843⟩⟩,⟨⟨Z560,(R (R Z4734 u8 8) u72 72),Z560,Z560⟩,⟨(R u84 Z1447 84),Z5528,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2314 109),Z6402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z7259,Z3018,Z3018⟩⟩,⟨⟨Z883,(R (R Z4827 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1590 93),Z5748,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3505,Z7693,(R (R Z167 u8 8) u20 20)⟩,⟨Z1140,Z5022,Z1140,Z1140⟩,⟨(R u108 Z1864 108),Z6070,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2749,Z6775,Z2749,Z2749⟩⟩,⟨⟨Z475,Z3759,Z7842,Z475⟩,⟨Z1341,(R (R Z5260 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2171,Z6230,Z2171,Z2171⟩,⟨Z2860,Z7054,Z2860,Z2860⟩⟩,⟨⟨Z593,(R (R Z4753 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1485 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),Z7307,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4850 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1654,(R (R Z5824 u39 39) u103 103),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3294,Z7513,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3300,Z7522,(R u1 Z8 1)⟩,⟨(R u84 Z970 84),(R (R Z4857 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3540,Z7700,(R u84 Z183 84)⟩,⟨Z1146,(R (R Z5035 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2758,Z6804,Z2758,Z2758⟩⟩,⟨⟨Z486,Z3773,Z7851,Z486⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨(R u108 Z2178 108),Z6242,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2870,Z7086,Z2870,Z2870⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4758 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1490 93),Z5624,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6452,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7312,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7544,(R u1 Z42 1)⟩,⟨(R u84 Z1026 84),(R (R Z4885 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1763 u97 97),Z5974,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3586,Z7738,(R Z269 u8 8)⟩,⟨Z1194,Z5103,Z1194,Z1194⟩,⟨Z1961,Z6122,Z1961,Z1961⟩,⟨Z2782,Z6845,Z2782,Z2782⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨Z2231,Z6280,Z2231,Z2231⟩,⟨Z2891,Z7179,Z2891,Z2891⟩⟩,⟨⟨Z715,(R (R Z4777 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1508 29),Z5676,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6488,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7349,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,Z7611,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4932,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z6686,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z314,Z3645,Z7768,Z314⟩,⟨Z1229,Z5144,Z1229,Z1229⟩,⟨Z2044,Z6164,Z2044,Z2044⟩,⟨Z2828,Z6869,Z2828,Z2828⟩⟩,⟨⟨Z543,Z3876,Z543,Z543⟩,⟨(R (R Z1435 u20 20) u60 60),Z5476,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2283 108),Z6372,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z2970 u60 60),Z7240,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4813 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1557 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2467 108),Z6524,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3208,Z7375,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,Z7674,(R u65 Z127 65)⟩,⟨Z1119,Z5003,Z1119,Z1119⟩,⟨(R u108 Z1852 108),Z6046,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2682 49),Z6759,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z7806,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5235,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6204,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2848,Z6949,Z2848,Z2848⟩⟩,⟨⟨Z565,(R (R Z4740 u8 8) u72 72),Z565,Z565⟩,⟨(R u124 Z1452 124),(R (R Z5564 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3024 u60 60),Z7266,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4836 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1595 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3267,Z7501,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,Z7529,(R u65 Z21 65)⟩,⟨Z980,(R (R Z4864 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1733 u33 33),Z5871,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2556 113),Z6606,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3547,Z7706,(R u1 Z195 1)⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z1928,Z6092,Z1928,Z1928⟩,⟨Z2764,Z6829,Z2764,Z2764⟩⟩,⟨⟨Z492,Z3795,Z492,Z492⟩,⟨Z1355,Z5283,Z1355,Z1355⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨Z2875,Z7092,Z2875,Z2875⟩⟩,⟨⟨Z618,(R (R Z4763 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1494 93),Z5637,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6460,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7320,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7554,(R u65 Z62 65)⟩,⟨(R u84 Z1030 84),(R (R Z4900 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5982,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3596,Z7743,Z282⟩,⟨Z1198,(R (R Z5119 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1967,Z6132,Z1967,Z1967⟩,⟨Z2786,Z6850,Z2786,Z2786⟩⟩,⟨⟨Z513,Z3849,Z513,Z513⟩,⟨Z1403,Z5436,Z1403,Z1403⟩,⟨(R u108 Z2270 108),Z6292,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2921 113),Z7184,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4783 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6496,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7356,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,Z7633,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z6018,Z1830,Z1830⟩,⟨(R (R Z2653 u20 20) u60 60),Z6696,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3652,Z7773,(R (R Z325 u8 8) u39 39)⟩,⟨Z1236,(R (R Z5165 u39 39) u103 103),Z1236,Z1236⟩,⟨(R (R Z2054 u8 8) u39 39),Z6178,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2836 u103 103),Z6873,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,⟨Z1440,(R (R Z5486 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6384,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z2983 124),Z7245,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4817 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1567 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6531,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3234,Z7386,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z7680,Z139⟩,⟨Z1127,Z5007,Z1127,Z1127⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6766,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,Z7814,(R u65 Z447 65)⟩,⟨Z1315,Z5247,Z1315,Z1315⟩,⟨Z2156,Z6216,Z2156,Z2156⟩,⟨Z2852,Z6991,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4744 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1456 84),Z5596,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3030 124),Z7271,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4840 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1624,Z5800,Z1624,Z1624⟩,⟨(R u49 Z2524 49),Z6566,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3274,Z7506,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z3309 124),Z7535,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1018 84),(R (R Z4874 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1737 u33 33),Z5954,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,Z6614,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3568,Z7719,(R u65 Z232 65)⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1943,Z6100,Z1943,Z1943⟩,⟨Z2772,Z6834,Z2772,Z2772⟩⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,⟨Z1359,(R (R Z5288 u39 39) u103 103),Z1359,Z1359⟩,⟨(R Z2212 u44 44),Z6260,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2880,Z7143,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4769 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5659,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6472,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7333,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z7567,(R u65 Z66 65)⟩,⟨(R u84 Z1034 84),Z4911,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5990,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z6674,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3620,Z7754,Z293⟩,⟨Z1205,Z5129,Z1205,Z1205⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨(R Z2810 u39 39),Z6854,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,Z3856,Z524,Z524⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R u108 Z2275 108),Z6356,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u113 Z2934 113),Z7203,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,(R (R Z4802 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1532 93),Z5703,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6504,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3179,Z7362,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,Z7650,(R u1 Z103 1)⟩,⟨Z1101,(R (R Z4983 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1842 u44 44),Z6026,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 Z2665 124),Z6712,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,Z7783,(R (R Z348 u72 72) u103 103)⟩,⟨(R u84 Z1245 84),Z5174,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2077 u103 103),Z6186,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2840,Z6877,Z2840,Z2840⟩⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,⟨(R u84 Z1444 84),Z5523,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2303 45),Z6394,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2997,Z7251,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4824 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1581 93),Z5743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6538,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3245,Z7397,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3500,Z7689,(R (R Z164 u8 8) u20 20)⟩,⟨Z1135,Z5012,Z1135,Z1135⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨Z2742,Z6771,Z2742,Z2742⟩⟩,⟨⟨Z466,Z3738,Z7836,Z466⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨(R u108 Z2164 108),Z6224,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2857,Z7025,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4749 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1469 29),Z5606,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3034 124),Z7285,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z954,(R (R Z4847 u8 8) u72 72),Z954,Z954⟩,⟨Z1641,Z5816,Z1641,Z1641⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3284,Z7510,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3319,Z7540,(R u1 Z38 1)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1759 u97 97),Z5962,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2579 49),Z6622,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z255,Z3577,Z7733,Z255⟩,⟨Z1184,Z5089,Z1184,Z1184⟩,⟨Z1951,Z6108,Z1951,Z1951⟩,⟨Z2776,Z6839,Z2776,Z2776⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1370,Z5299,Z1370,Z1370⟩,⟨(R u108 Z2222 108),Z6272,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2886,Z7165,Z2886,Z2886⟩⟩,⟨⟨Z671,(R (R Z4773 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1503 29),Z5668,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6480,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3096 124),Z7343,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,Z7601,(R u65 Z70 65)⟩,⟨(R u84 Z1038 84),Z4925,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5998,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z6681,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3639,Z7760,(R Z297 u72 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5140 u39 39) u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1976,Z6154,Z1976,Z1976⟩,⟨Z2817,Z6859,Z2817,Z2817⟩⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R u108 Z2279 108),Z6364,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2953,Z7207,Z2953,Z2953⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4806 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),Z5713,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2451 16),Z6516,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3195,Z7369,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z7659,(R u65 Z117 65)⟩,⟨Z1112,Z4991,Z1112,Z1112⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6754,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3691,Z7793,(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6196,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2844,Z6901,Z2844,Z2844⟩⟩,⟨⟨Z561,(R (R Z4736 u8 8) u72 72),Z561,Z561⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5530,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2315 109),Z6404,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3019,Z7260,Z3019,Z3019⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4829 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),Z5749,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,Z7492,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3506,Z7695,(R u84 Z175 84)⟩,⟨Z1142,Z5027,Z1142,Z1142⟩,⟨Z1867,Z6072,Z1867,Z1867⟩,⟨Z2750,Z6777,Z2750,Z2750⟩⟩,⟨⟨Z478,Z3762,Z7844,Z478⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨(R u108 Z2173 108),Z6231,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2864,Z7082,Z2864,Z2864⟩⟩,⟨⟨Z594,(R (R Z4754 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3080 124),Z7308,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5827 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3295 124),Z7514,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40875 ok40875)
