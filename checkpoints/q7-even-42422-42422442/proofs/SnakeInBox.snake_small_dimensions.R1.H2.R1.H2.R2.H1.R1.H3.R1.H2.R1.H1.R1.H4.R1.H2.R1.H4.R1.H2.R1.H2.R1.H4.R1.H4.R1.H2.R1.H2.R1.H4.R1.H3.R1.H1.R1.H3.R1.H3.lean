import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s27578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 3288637449) (lf 117659287601196) (lf 3288637449) (lf 3288637449)) (node (lf 57729259987013) (lf 1130522267014070342) (lf 57729259987013) (lf 57729259987013)) (lf 942187)) (node (node (lf 109960827576454) (lf 3227975) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362477615) (lf 136353133035596) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 8560226073697495678984) (lf 121509793800333) (lf 121509793800333)) (lf 9224444023324234301610)) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577388723) (lf 1130522263121756172) (lf 16577388723) (lf 16577388723)) (node (lf 134705007239381) (lf 7305703376888051138596) (lf 134705007239381) (lf 134705007239381)) (lf 136905641205941)) (node (node (lf 963870386419851398) (lf 109963242962996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592311) (lf 882795697320525860) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 9003074058645175894072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775456473))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 109963242962996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333745161) (lf 1130534362313244752) (lf 57730333745161) (lf 57730333745161)) (lf 7852564549)) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 85221278965768) (lf 1466419) (lf 1466419)) (node (lf 1071978771065159878) (lf 8781388846397831544844) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 116557896908816) (lf 114910844559501) (lf 114910844559501)) (node (lf 136901614297269) (lf 1130522263255973902) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254295) (lf 9076626836764408348708) (lf 65426915254295) (lf 65426915254295)) (lf 113039213253971786519593046)) (node (node (lf 12684861581) (lf 123158724870216) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 1130511270421233712) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 9076861061328427384936) (lf 1810525) (lf 1810525)) (lf 2089211))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 123157516910646) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 1130537662458789992) (lf 128107668906181) (lf 128107668906181)) (lf 7047274567)) (node (node (lf 17043571204107) (lf 3162467) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337380) (lf 891797947497889800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 8781388847497343172622) (lf 14027432137) (lf 14027432137)) (lf 16040943791)) (node (node (lf 1220629) (lf 7527172381168909221904) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 1130517865612050452) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571270) (lf 8560226089090658467876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310421687)) (node (node (lf 12953297041) (lf 139652204838996) (lf 12953297041) (lf 12953297041)) (node (lf 46734412128261) (lf 882806692436803640) (lf 46734412128261) (lf 46734412128261)) (lf 14832803997) (lf 1148555360443547838))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 9150539933640156676168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1925323) (lf 6493992579054663139336) (lf 1925323) (lf 1925323)) (lf 13282196222757368004680)) (node (node (lf 10671480967) (lf 3162479) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 698136016963354636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 8560027921910960783380) (lf 16309215443) (lf 16309215443)) (lf 66528305913909)) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1130504671606538262) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987481672) (lf 7674674293757002055728) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 66528440295513)) (node (node (lf 125906229502117) (lf 116558702215196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (lf 17114587351) (lf 3219847)))) (node (node (node (node (lf 155655) (lf 3211535) (lf 155655) (lf 155655)) (node (lf 7046733833) (lf 139649520484396) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453641) (lf 1130533262130511942) (lf 44535120453641) (lf 44535120453641)) (lf 1990885)) (node (node (lf 9597722763) (lf 3539273) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9150548947436481200212) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 9076861008551869251592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68726792233005)) (node (node (lf 97316511015053) (lf 3449251) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925142) (lf 1130533258238197772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 8707655926492527198244) (lf 134704738771093) (lf 134704738771093)) (lf 139104664330421)) (node (node (lf 1286299) (lf 136351522422836) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 936838892849070116) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 8560226106682844512324) (lf 2056413) (lf 2056413)) (lf 136905641238713))) (node (node (node (lf 2483134469) (lf 3440925) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 116560312827956) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 1044953871208480856) (lf 119310502125765) (lf 119310502125765)) (lf 16443580645)) (node (node (lf 112710479093899) (lf 3178841) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 1130481580922486792) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065127054) (lf 9002839847275296391180) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1135037413930401964)) (node (node (lf 14027202705) (lf 7379400270195359711248) (lf 14027202705) (lf 14027202705)) (node (lf 1116998273120780468) (lf 1130533258372415502) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441748167) (lf 8560172045895129923620) (lf 119311441748167) (lf 119311441748167)) (lf 113039213253971785714155574)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 1130517867491098672) (lf 4362543153) (lf 4362543153)) (lf 6510321693) (lf 139104664527069))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 112163071557696) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 1130534364192292972) (lf 119311039013001) (lf 119311039013001)) (lf 16040927463)) (node (node (lf 9961376916589078724614) (lf 3342691) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740197) (lf 972862740790706184) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 8560117990604973473806) (lf 14027399313) (lf 14027399313)) (lf 1144045712696983726)) (node (node (lf 29139004465157) (lf 112159850332176) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056383) (lf 1062934734143586324) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061472918) (lf 9076734923155465437220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372063017957968363734)) (node (node (lf 105563720745104) (lf 1835104) (lf 105563720745104) (lf 105563720745104)) (node (lf 11953940565910847266820) (lf 1130517868027969592) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9298167940976408625308) (lf 8523849825))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 9150593976835685220424) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 9002749773083725561864) (lf 44535388872717) (lf 44535388872717)) (lf 136355080093924)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 738675560435449868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 9002983966861419020308) (lf 1744981) (lf 1744981)) (lf 112434676557187077582389300)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 1130517865746268182) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 9002983982254581809200) (lf 123709622509769) (lf 123709622509769)) (lf 8121131097)) (node (node (lf 125355869642884) (lf 136350046027806) (lf 125355869642884) (lf 125355869642884)) (node (lf 1468229558448218118) (lf 1130522266879852612) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 17114587295) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 7896125293534955274286) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852101) (lf 1130538759688732742) (lf 48933703852101) (lf 48933703852101)) (lf 133056612319460)) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526737) (lf 123159664394326) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027415751) (lf 6493992581253686394892) (lf 14027415751) (lf 14027415751)) (lf 13429788191944845393964)) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 1107970729880502284) (lf 66524279136309) (lf 66524279136309)) (node (lf 8117540287063797563540) (lf 7231952429390097743908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298276040563618382004)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 1062939682415673380) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 9076861041537218084932) (lf 2056415) (lf 2056415)) (lf 1121531563521933496))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 123157382692916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 1071975468972752984) (lf 128107132035271) (lf 128107132035271)) (lf 15906676933)) (node (node (lf 112711552966797) (lf 3342681) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 1130485978969063432) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 6051207674188580175886) (lf 44535388905489) (lf 44535388905489)) (lf 69826438324271)) (node (node (lf 3422740499) (lf 7822194185559232315408) (lf 3422740499) (lf 3422740499)) (node (lf 499763) (lf 738675560972320788) (lf 499763) (lf 499763)) (node (lf 135804653084887) (lf 9076680879959936892964) (lf 135804653084887) (lf 135804653084887)) (lf 136905775538359)) (node (node (lf 10671546511) (lf 136353133035596) (lf 10671546511) (lf 10671546511)) (node (lf 106115557171377) (lf 1130531061630828592) (lf 106115557171377) (lf 106115557171377)) (lf 6241755165) (lf 1139548161054572732))) (node (node (node (lf 4764852231) (lf 3359023) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 136352327729216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 1130538762238869612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577847527)) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 1062934733338279944) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 9002983963562884136974) (lf 123709085556881) (lf 123709085556881)) (lf 16577896691)) (node (node (lf 10182981059645083369476) (lf 123154966773776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 1130537656821645332) (lf 1400987) (lf 1400987)) (node (lf 48934106603593) (lf 9002983975657512042532) (lf 48934106603593) (lf 48934106603593)) (lf 2039929)) (node (node (lf 123158188507280) (lf 7379472334386467536924) (lf 123158188507280) (lf 123158188507280)) (node (lf 112713432342661) (lf 1130531062167699512) (lf 112713432342661) (lf 112713432342661)) (lf 8523604055) (lf 8523620417))) (node (node (node (lf 4899086345) (lf 3178821) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 9298276015816687157320) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 8707691939896383438856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136355080077512)) (node (node (lf 26939175854089) (lf 3391859) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570728498) (lf 1130504670935449612) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 64327135043605) (lf 7674584207470803320854) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028083)) (node (node (lf 118208171532435) (lf 116559775957036) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 1130533258909286422) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930389) (lf 9002893914660080746552) (lf 136904298930389) (lf 136904298930389)) (lf 66528305946681)) (node (node (lf 15503646895) (lf 105564659515436) (lf 15503646895) (lf 15503646895)) (node (lf 15503794375) (lf 1130533261996294212) (lf 15503794375) (lf 15503794375)) (lf 15101321433) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 7379562419573154644020) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1130531063778312272) (lf 48933166948361) (lf 48933166948361)) (lf 7047258181)) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995961004) (lf 138553498501216) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040681671) (lf 7674584201973245181964) (lf 16040681671) (lf 16040681671)) (lf 130307900154029)) (node (node (lf 97316510998665) (lf 94567664025616) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543157) (lf 1130493675953225742) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 8560118002699601379364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023543)) (node (node (lf 10478164998020038606860) (lf 138551351017536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 1130538757407031332) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 9003074071839315427408) (lf 1728667) (lf 1728667)) (lf 1121530463204868280))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 109963377180726) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1062977065811017832) (lf 128106595147913) (lf 128106595147913)) (lf 15369543845)) (node (node (lf 7527046286980976582794) (lf 3375457) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 828747552714588168) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632368042000) (lf 7305649321597894688782) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1648386740300070958)) (node (node (lf 12013723795) (lf 7895990169053459496976) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 1130504671472320532) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 8707755005684329529380) (lf 135804250415255) (lf 135804250415255)) (lf 136905775440087)) (node (node (lf 15100797085) (lf 123159530176596) (lf 15100797085) (lf 15100797085)) (node (lf 869299194305118384) (lf 1098975076504469552) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980386013) (lf 8523800687))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 1130538762775740532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023655)) (node (node (lf 10671497359) (lf 3195245) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 1098963530357309448) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933395) (lf 6789140490831622602772) (lf 5704933395) (lf 5704933395)) (lf 16577880243)) (node (node (lf 810733704834072708) (lf 100066027552796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 1130493676490096662) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332425) (lf 9076843009546522525732) (lf 53332287332425) (lf 53332287332425)) (lf 66528440393785)) (node (node (lf 3557072901) (lf 7822230220953321111580) (lf 3557072901) (lf 3557072901)) (node (lf 954875284611965060) (lf 1130534360702631992) (lf 954875284611965060) (lf 954875284611965060)) (lf 1843423) (lf 8120967233))) (node (node (node (lf 79174032212100) (lf 3293509) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959783715651726) (lf 9298113888429124780108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 8560172030501967134728) (lf 130306155323589) (lf 130306155323589)) (lf 16040960235)) (node (node (lf 44531361882121) (lf 3309941) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639127) (lf 1130512367516958732) (lf 12416639127) (lf 12416639127)) (node (lf 102762974726246480931749908) (lf 9076536757075279380502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104664576181)) (node (node (lf 819742003734659206) (lf 139649520484396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1130538756467507222) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962530504) (lf 8707800052675719594040) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66527500640313)) (node (node (lf 15436464262) (lf 7896125292435443646508) (lf 15436464262) (lf 15436464262)) (node (lf 1035945575462789254) (lf 1130537660042870852) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 843877) (lf 3227913))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 7046832165) (lf 123156845821996) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 1044943975603830854) (lf 40136939708425) (lf 40136939708425)) (lf 1594336947366314084)) (node (node (lf 109960827576452) (lf 3260743) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719377) (lf 138552156323916) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 8707800026287440527368) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 10035389090457605734408) (lf 3277175) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135801968418967) (lf 1044920335097200652) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510599237781) (lf 7674638258362913259556) (lf 121510599237781) (lf 121510599237781)) (lf 136905641074869)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1130511269615927332) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 9076861034940148318264) (lf 1827037) (lf 1827037)) (lf 136905775456441))) (node (node (node (lf 2483101701) (lf 3326231) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9371846808334429126708) (lf 1417261) (lf 1417261)) (node (lf 99135754491495030974873608) (lf 1130537660848177232) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7852564517)) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 698134917183275016) (lf 3691421747) (lf 3691421747)) (node (lf 999913480043151502) (lf 9076536751577721241612) (lf 999913480043151502) (lf 999913480043151502)) (lf 1135037413930598604)) (node (node (lf 11879456905) (lf 117657408552976) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 1044920335231418382) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 7305793448880598712356) (lf 65426780905495) (lf 65426780905495)) (lf 113039213253971786519593014)) (node (node (lf 14832607389) (lf 1638472) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 891809493645049904) (lf 17114325167) (lf 17114325167)) (node (lf 6510321749) (lf 9076870070726705397868) (lf 6510321749) (lf 6510321749)) (lf 2056435))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 139650191573046) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 1108013062084804712) (lf 119310502109321) (lf 119310502109321)) (lf 7986864231)) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 9002749776382260445198) (lf 15101206733) (lf 15101206733)) (lf 17114718439)) (node (node (lf 29139004465171) (lf 109960827043856) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 1130522263658627092) (lf 1564851) (lf 1564851)) (node (lf 8191327264458147414166) (lf 8707800041680603316260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310323415)) (node (node (lf 15100780689) (lf 1753174) (lf 15100780689) (lf 15100780689)) (node (lf 11953940565911115726917) (lf 1130511270958104632) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16980353229) (lf 1148555359906676926))) (node (node (node (lf 1237127) (lf 3277113) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 9298113886230101524552) (lf 11879702699) (lf 11879702699)) (node (lf 1663115) (lf 6789140484234552836104) (lf 1663115) (lf 1663115)) (lf 136904835915977)) (node (node (lf 11745222791) (lf 3211631) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 698139315498287116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9076536755975767752724) (lf 14430134419) (lf 14430134419)) (lf 68727329169461)) (node (node (lf 954862087519248516) (lf 1277980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074909) (lf 882790749182656534) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 8707691961886615994416) (lf 123709622509781) (lf 123709622509781)) (lf 66528440295481)) (node (node (lf 125906229436549) (lf 7527046288075924013086) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655336967) (lf 936856485035114564) (lf 47833655336967) (lf 47833655336967)) (lf 14967038111) (lf 3260675)))) (node (node (node (node (lf 155659) (lf 3244303) (lf 155659) (lf 155659)) (node (lf 3825606665) (lf 100067235512366) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 1071965573368102982) (lf 57730333745223) (lf 57730333745223)) (lf 1925351)) (node (node (lf 11476770955) (lf 3162443) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 136353669906516) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 6051171644292049518604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429788191944845590604)) (node (node (lf 9731956873) (lf 3187075) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 1071941932861472780) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 8781442902787499622436) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493)) (node (node (lf 1302683) (lf 116560447045686) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 1130517866685792292) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 8707800059272789360708) (lf 1810587) (lf 1810587)) (lf 136905641107641))) (node (node (node (lf 4630618117) (lf 3473693) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 9371900851529957670964) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1130531064315183192) (lf 128106595147973) (lf 128106595147973)) (lf 15638241477)) (node (node (lf 112709673787525) (lf 3211609) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 698139315229851656) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 8707908114877520871436) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 6420241635954756255760) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 136351858475188) (lf 1071941932995690510) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804250415315) (lf 8707745998485074772004) (lf 135804250415315) (lf 135804250415315)) (lf 113039213249465437307715638)) (node (node (lf 10551816850382935736334) (lf 116561923440716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 972874286937866288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6241820749) (lf 139104664527037))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 1099008061853302892) (lf 128107132035209) (lf 128107132035209)) (lf 16577798375)) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 1130522262853320712) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206673) (lf 9002839848374808018958) (lf 15101206673) (lf 15101206673)) (lf 1990771)) (node (node (lf 46732801187861) (lf 116557896908816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 1130533258775068692) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 8560262117887677497380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957968363702)) (node (node (lf 123155906789520) (lf 2031736) (lf 123155906789520) (lf 123155906789520)) (node (lf 11953940565911115702276) (lf 972878684984377400) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6510338135) (lf 8523849793))) (node (node (node (lf 1140924423) (lf 3408193) (lf 1140924423) (lf 1140924423)) (node (lf 131403519221903) (lf 136352864600136) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 8707655911099364409352) (lf 59928820162573) (lf 59928820162573)) (lf 128108541542600)) (node (node (lf 9346855575561) (lf 3309935) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 1130493675819008012) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 9076861015148939018260) (lf 64327403610181) (lf 64327403610181)) (lf 112434676557187077582258228)) (node (node (lf 10256632915856606773254) (lf 98967589650476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107741) (lf 1044920335768289302) (lf 8389107741) (lf 8389107741)) (node (lf 136904298930391) (lf 9076861030542101807152) (lf 136904298930391) (lf 136904298930391)) (lf 8121131065)) (node (node (lf 125356406513796) (lf 7084333445201925619756) (lf 125356406513796) (lf 125356406513796)) (node (lf 12027736550504451858438) (lf 1044942876092203076) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1843297) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 1204357) (lf 1204357)) (node (lf 1333122668064702472) (lf 112161863598126) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 57729796874309) (lf 972891879123910736) (lf 57729796874309) (lf 57729796874309)) (lf 1876069)) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 106114751783057) (lf 136353804124246) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730823) (lf 6789140486433576091660) (lf 16040730823) (lf 16040730823)) (lf 13429788191944442740780)) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 4362543159) (lf 1130538755796418572) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 7305739405685070168100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9150688575524852891828)) (node (node (lf 10478020865789331144716) (lf 139650191573046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 1071946881670430756) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 8560226107782356140102) (lf 1826971) (lf 1826971)) (lf 1121531563521802424))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 139650057355316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1130534362850115672) (lf 114912455614601) (lf 114912455614601)) (lf 15906676901)) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308920467) (lf 738675560167014408) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 6493992582353198022670) (lf 53331750395921) (lf 53331750395921)) (lf 69826438291503)) (node (node (lf 10134659219) (lf 7895981161854204739600) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 792718756500865044) (lf 499755) (lf 499755)) (node (lf 122610110881943) (lf 7674737337554715590692) (lf 122610110881943) (lf 122610110881943)) (lf 140204444672231)) (node (node (lf 14966579351) (lf 138552156323916) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 1062946279485440048) (lf 12953559225) (lf 12953559225)) (lf 8389369885) (lf 1139548160517701820))) (node (node (node (lf 4764917767) (lf 3457327) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486540) (lf 138551351017536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 1130537662861443182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040911047)) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 134702859493557) (lf 1130533257969762312) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008921229187940496) (lf 9076770939857856561166) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443662547)) (node (node (lf 10182981059645553156100) (lf 136349106503696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2056363) (lf 1107970730417373204) (lf 2056363) (lf 2056363)) (node (lf 66526426882133) (lf 9076770951952484466724) (lf 66526426882133) (lf 66526426882133)) (lf 8121147509)) (node (node (lf 123158188490896) (lf 7527046286976412385308) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377247941) (lf 1062950677531951160) (lf 125908377247941) (lf 125908377247941)) (lf 6376054815) (lf 8389599329))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226767) (lf 9372062992111659581512) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 9002839845076273135624) (lf 130305886871749) (lf 130305886871749)) (lf 1925227)) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 882790748511567884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 7969732112650693017622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320661)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1130534358420930582) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930377) (lf 8707755016679445807160) (lf 136904298930377) (lf 136904298930377)) (lf 8121032793)) (node (node (lf 15503581319) (lf 7527172396562072010796) (lf 15503581319) (lf 15503581319)) (node (lf 127008023060679) (lf 1071964473856475204) (lf 127008023060679) (lf 127008023060679)) (lf 15101305049) (lf 3547567)))) (node (node (node (node (lf 80273610948740) (lf 3293461) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 7527136372163099492404) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 1062963871671484496) (lf 57729259970569) (lf 57729259970569)) (lf 7852630117)) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318457409680) (lf 139653010145376) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845511) (lf 7969732107153134878732) (lf 16040845511) (lf 16040845511)) (lf 139104127590605)) (node (node (lf 114908697043081) (lf 100065222246416) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023605) (lf 792718756098211854) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761367) (lf 8707691955289546227748) (lf 1761367) (lf 1761367)) (lf 69827109511255)) (node (node (lf 10537312397) (lf 139650862661696) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 828759098861748272) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 9076861048134287851600) (lf 2056395) (lf 2056395)) (lf 1040507))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 9298059833138968330294) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 1130533264412213352) (lf 119311039013061) (lf 119311039013061)) (lf 1892455)) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 1130504670667014152) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513254010118275088) (lf 7674584203072756809742) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 13503584176538450182190)) (node (node (lf 14161207443) (lf 7379508356586416799760) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 882790749048438804) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 9002902910864219226148) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440055)) (node (node (lf 12953313425) (lf 1736788) (lf 12953313425) (lf 12953313425)) (node (lf 1613893) (lf 1130537658700693552) (lf 1613893) (lf 1613893)) (lf 15101304989) (lf 115457101795695841518534718))) (node (node (node (lf 13355786375) (lf 3473717) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 9298077857433082495048) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 8707493781512778776584) (lf 5167996939) (lf 5167996939)) (lf 1892551)) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460757) (lf 1130537656016338952) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 7231862348601457147924) (lf 14430150867) (lf 14430150867)) (lf 16309182643)) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 792718756635082774) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769429) (lf 9003074047650059616292) (lf 66526963769429) (lf 66526963769429)) (lf 8121147497)) (node (node (lf 29140078338053) (lf 7822320292945868685340) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878649892996) (lf 1130537659237564472) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 17114603743) (lf 3162371))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 9002893888271801679880) (lf 114912724033677) (lf 114912724033677)) (lf 15906726091)) (node (node (lf 44533509398541) (lf 3162487) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577405111) (lf 936833944040112140) (lf 16577405111) (lf 16577405111)) (node (lf 119311307530437) (lf 9076861016248450646038) (lf 119311307530437) (lf 119311307530437)) (lf 139104933028069)) (node (node (lf 963857191810515078) (lf 1425454) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 792723704772952100) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867454570696) (lf 9002947957855609290808) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775554793)) (node (node (lf 15436529798) (lf 8265060173910305767468) (lf 15436529798) (lf 15436529798)) (node (lf 1646665) (lf 1107993270875504708) (lf 1646665) (lf 1646665)) (lf 876645) (lf 3260681))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 3825508361) (lf 136350985551916) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852103) (lf 1130531063107223622) (lf 48933703852103) (lf 48933703852103)) (lf 1892581)) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 139651667968076) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132676) (lf 8707836055084459556872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68726792478797)) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454263) (lf 1130531059214909452) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771141) (lf 7969786163542802956324) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461525)) (node (node (lf 237595) (lf 117659824472116) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 891802896575283236) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 7674737355146901635140) (lf 1810643) (lf 1810643)) (lf 136905775325369))) (node (node (node (lf 4630585349) (lf 3375389) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7822338320538517733428) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 1107999867945271376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 6778560549)) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187603) (lf 1130480481410842632) (lf 3557187603) (lf 3557187603)) (node (lf 1071971074081079438) (lf 8707655913298387664908) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1135037413930598572)) (node (node (lf 14026940553) (lf 1179664) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184565) (lf 1130531059349127182) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151174) (lf 7674728330355460833316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 113039213253971786519461942)) (node (node (lf 103914386137229) (lf 136352864600136) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 1130512369932877872) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 9076897092324469669996) (lf 6510321741) (lf 6510321741)) (lf 2056427))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812916909) (lf 109964048269376) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 1130538761970434152) (lf 128106595131529) (lf 128106595131529)) (lf 7449927751)) (node (node (lf 25840603750411) (lf 3228003) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568007182266614972436) (lf 936833943771676680) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027432081) (lf 9076536752677232869390) (lf 14027432081) (lf 14027432081)) (lf 16040911023)) (node (node (lf 46731190509587) (lf 7822338300747308433424) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 1044920335634071572) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 8781587017975575740452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310323383)) (node (node (lf 15101075613) (lf 136353804124246) (lf 15101075613) (lf 15101075613)) (node (lf 11953868503918762827780) (lf 891813891691561016) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 14832738461) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 7674584199774221926408) (lf 1679437) (lf 1679437)) (lf 136904835899593)) (node (node (lf 11745353871) (lf 3244399) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 1130484879725854732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 7674674278363839266836) (lf 16309182611) (lf 16309182611)) (lf 64328208916533)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1130511268676403222) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764553) (lf 8560226095687728234544) (lf 119311441764553) (lf 119311441764553)) (lf 66528440164409)) (node (node (lf 98967590576260) (lf 105563719991326) (lf 98967590576260) (lf 98967590576260)) (node (lf 1468229559387750471) (lf 1130517868833275972) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 2089183) (lf 3285391)))) (node (node (node (node (lf 1161938600137375748) (lf 3260687) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046897713) (lf 7896107279136445759534) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 1130534361642156102) (lf 48933166964745) (lf 48933166964745)) (lf 1990887)) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 4362477585) (lf 138552693194836) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429788191944845590572)) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737953558581) (lf 1098963530625744908) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 9002803831672416895012) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513108)) (node (node (lf 1269907) (lf 117659958689846) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 972867689868099620) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 8707836088069808390212) (lf 1827027) (lf 1827027)) (lf 136904835801273))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 117659824472116) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 1062968269717995608) (lf 110514274869385) (lf 110514274869385)) (lf 15638241445)) (node (node (lf 112711552868493) (lf 3277145) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 1130484879457419272) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 9076861010750892507148) (lf 1712209) (lf 1712209)) (lf 1135037413527748780)) (node (node (lf 1204243) (lf 7379472327789397770256) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1130534357884059662) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 8781532974780047196196) (lf 119311441748119) (lf 119311441748119)) (lf 140204444672243)) (node (node (lf 10551960982613777399830) (lf 117661435084876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 1130522265537675312) (lf 12953575609) (lf 12953575609)) (lf 6241820701) (lf 1139548161054703836))) (node (node (node (lf 4764803079) (lf 3457325) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 117660629778496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 1130537662727225452) (lf 128107668906121) (lf 128107668906121)) (lf 15638257863)) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702591025331) (lf 1044920334828765192) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 9076626824669780443150) (lf 123709085556937) (lf 123709085556937)) (lf 7986913395)) (node (node (lf 10182981046450943836164) (lf 117657408552976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466523) (lf 1071941933398343700) (lf 1466523) (lf 1466523)) (node (lf 1777753) (lf 8707836070477622345764) (lf 1777753) (lf 1777753)) (lf 9150697582724241866934)) (node (node (lf 123158188507292) (lf 2064508) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747322053) (lf 1130522266074546232) (lf 117111747322053) (lf 117111747322053)) (lf 8523620447) (lf 8523817057))) (node (node (node (lf 4899020807) (lf 3522881) (lf 4899020807) (lf 4899020807)) (node (lf 11745452175) (lf 138551887888456) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 9002803816279254106120) (lf 59928551661581) (lf 59928551661581)) (lf 1117020816129425608)) (node (node (lf 26939175854093) (lf 3342703) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 792718755963994124) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 7231862349700968775702) (lf 48933972254741) (lf 48933972254741)) (lf 112434528969722038816768052)) (node (node (lf 10256777044238822162438) (lf 109962706092076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 1130531059885998102) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043081) (lf 7969876246530466807864) (lf 136903762043081) (lf 136903762043081)) (lf 66528306077785)) (node (node (lf 1026919682631049348) (lf 7895990184446622285868) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 1130531062973005892) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 6510288977) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7822239241346715402292) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130522267685158992) (lf 44535120437257) (lf 44535120437257)) (lf 7315726437)) (node (node (lf 42332338626571) (lf 3211601) (lf 42332338626571) (lf 42332338626571)) (node (lf 106114751766673) (lf 9298276023513268551766) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027382927) (lf 7231862344203410636812) (lf 14027382927) (lf 14027382927)) (lf 139104127639757)) (node (node (lf 114910844559503) (lf 3506559) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524816023607) (lf 1130485979371716622) (lf 66524816023607) (lf 66524816023607)) (node (lf 9002984002601856041108) (lf 7674674287159932289060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298262528114529304756)) (node (node (lf 10478164980977407000588) (lf 109964048269376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 1098968479434702884) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 9076861042636729712710) (lf 1728715) (lf 1728715)) (lf 9187586568371679461560))) (node (node (node (lf 11074084997) (lf 3473695) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 105565330604086) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 1130537661385048152) (lf 128107668906183) (lf 128107668906183)) (lf 16443547845)) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1089971177462849682) (lf 792718755695558664) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750363153) (lf 6789140487533087719438) (lf 53331750363153) (lf 53331750363153)) (lf 13503584176538450182190)) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 1130500273425743892) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 7969885242734605287460) (lf 135804250415303) (lf 135804250415303)) (lf 140204444672215)) (node (node (lf 8191210140077751713934) (lf 139651667968076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 1130533260654116912) (lf 12953559217) (lf 12953559217)) (lf 15101305045) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3506479) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 139650862661696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 1108016360619688046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1958119)) (node (node (lf 9731956871) (lf 3342697) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 1071941932593037320) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9076861011850404134926) (lf 1728595) (lf 1728595)) (lf 16443662515)) (node (node (lf 117110136348821) (lf 138548129792016) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 1130538756333289492) (lf 2056347) (lf 2056347)) (node (lf 53332287348809) (lf 8781695104366632828964) (lf 53332287348809) (lf 53332287348809)) (lf 66528440393833)) (node (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1130533261190987832) (lf 117111747289221) (lf 117111747289221)) (lf 8523603999) (lf 8389599297))) (node (node (node (lf 110510650499207) (lf 3227973) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583343) (lf 9372081006510169096264) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 7305793433487435923464) (lf 112713566560397) (lf 112713566560397)) (lf 7449976939)) (node (node (lf 44533509398543) (lf 3195253) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416639155) (lf 1130511268005314572) (lf 12416639155) (lf 12416639155)) (node (lf 102762089264516544363790356) (lf 8560027923010472411158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320629)) (node (node (lf 118208171532423) (lf 1409068) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 1130537656955863062) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905638600) (lf 9002902921859335503928) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 8121032761)) (node (node (lf 12215238790) (lf 7822320301741961707564) (lf 12215238790) (lf 12215238790)) (node (lf 15503909063) (lf 1130534361507938372) (lf 15503909063) (lf 15503909063)) (lf 15101272273) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3162391) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1130533262801600592) (lf 57730333810761) (lf 57730333810761)) (lf 7315693637)) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 138555109113976) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966907023) (lf 8560027917512914272268) (lf 14966907023) (lf 14966907023)) (lf 139104127590573)) (node (node (lf 11879456909) (lf 109960827043856) (lf 11879456909) (lf 11879456909)) (node (lf 11511308769138242404404) (lf 828747553117241358) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 65426915254343) (lf 8781478931584518651940) (lf 65426915254343) (lf 65426915254343)) (lf 66528440148023)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (node (lf 12819292319) (lf 1130504673351368752) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 9003074076237361938520) (lf 1663131) (lf 1663131)) (lf 1007731))) (node (node (node (lf 13221601413) (lf 3195173) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 112162400469046) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 1071984265065775208) (lf 128107132035269) (lf 128107132035269)) (lf 7449944167)) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864341) (lf 882790748243132424) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060496) (lf 7969732108252646506510) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 17114718443)) (node (node (lf 14161436819) (lf 7822230214356251344912) (lf 14161436819) (lf 14161436819)) (node (lf 1548459) (lf 1130511268542185492) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 9076689887159191650340) (lf 135804116164759) (lf 135804116164759)) (lf 136905775308983)) (node (node (lf 15100797073) (lf 136353669906516) (lf 15100797073) (lf 15100797073)) (node (lf 46734412161093) (lf 1107982275759226928) (lf 46734412161093) (lf 46734412161093)) (lf 14832804045) (lf 1148555360443678942))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 11142112670088899674126) (lf 7896161336625625464904) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1486246156249423882) (lf 7674512142180183867400) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 1908841)) (node (node (lf 10671480971) (lf 3309933) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 1107970729612066824) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 7305649324896429572116) (lf 16309199059) (lf 16309199059)) (lf 9224480056519836713138)) (node (node (lf 954862087519248530) (lf 109961632350236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575901) (lf 1130500273559961622) (lf 4362575901) (lf 4362575901)) (node (lf 12691900403601495457864) (lf 9076861023945032040484) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8121147481)) (node (node (lf 10773348927599370608644) (lf 109961632350236) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276696404100) (lf 1130538758749208632) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15101321375) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622125) (lf 9150548943038434689100) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 7674737322161552801800) (lf 130306155323533) (lf 130306155323533)) (lf 15906726059)) (node (node (lf 44533509398537) (lf 3211639) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669463) (lf 1130517865075179532) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 6789194542823244169252) (lf 134704738771155) (lf 134704738771155)) (lf 139104933028053)) (node (node (lf 963870386419851410) (lf 100067638165556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 1130500274499485732) (lf 16980091037) (lf 16980091037)) (node (lf 1117015867454554312) (lf 8707836081472738623544) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775554777)) (node (node (lf 126456052433030) (lf 112161729380396) (lf 126456052433030) (lf 126456052433030)) (node (lf 44535120453701) (lf 1130538759554515012) (lf 44535120453701) (lf 44535120453701)) (lf 942181) (lf 3293449))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90119) (lf 90119)) (node (lf 7046897701) (lf 138550008840236) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874311) (lf 1062958374113345606) (lf 57729796874311) (lf 57729796874311)) (lf 1925349)) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 4362477613) (lf 8265105231896812109908) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 9002983960264349253640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 59930162339885)) (node (node (lf 9731956877) (lf 3342711) (lf 9731956877) (lf 9731956877)) (node (lf 16577388695) (lf 1062934733606715404) (lf 16577388695) (lf 16577388695)) (node (lf 119311307415701) (lf 8560081973902582349860) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461493)) (node (node (lf 253979) (lf 1474612) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 1130512369127571492) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 8560181070686570725444) (lf 1810635) (lf 1810635)) (lf 136905641238745))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 112162266251316) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 1130538760359821392) (lf 114912455614661) (lf 114912455614661)) (lf 15906709733)) (node (node (lf 95118293049483) (lf 3424599) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717953587) (lf 698136016694919176) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065159822) (lf 8707691942095406694412) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1067481769849749676)) (node (node (lf 114910844559497) (lf 136349106503696) (lf 114910844559497) (lf 114910844559497)) (node (lf 105565532897460) (lf 1062934733740933134) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151126) (lf 7969876235535350530084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113038991888536552793096246)) (node (node (lf 8117414155484147122316) (lf 138551887888456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 936845489918836784) (lf 1581121) (lf 1581121)) (lf 8389402717) (lf 8389566573))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 9298059838636526469184) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 1071986464089030764) (lf 128107668971721) (lf 128107668971721)) (lf 7986798663)) (node (node (lf 25840603750407) (lf 3309923) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025196665124454420) (lf 1130517864806744072) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206729) (lf 7969822180245194080270) (lf 15101206729) (lf 15101206729)) (lf 17114718383)) (node (node (lf 46732801122323) (lf 7896125277042280857616) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564827) (lf 1130531059751780372) (lf 1564827) (lf 1564827)) (node (lf 9076770979996205891734) (lf 9002947946860493013028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310192311)) (node (node (lf 15101075601) (lf 139652339056726) (lf 15101075601) (lf 15101075601)) (node (lf 11953940561512800755716) (lf 1130512370469748792) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16980353181) (lf 8523849849))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 11879702671) (lf 123158724870216) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162629) (lf 8707601867903835865096) (lf 59928820162629) (lf 59928820162629)) (lf 1117020816129425608)) (node (node (lf 6420178585566483398790) (lf 3260783) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 698140415009931276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771796639890) (lf 8560226080294565445652) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 112434676557187077582389332)) (node (node (lf 47830836371475) (lf 1294366) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009373) (lf 936833944711200790) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 8707836077074692112432) (lf 136903762043093) (lf 136903762043093)) (lf 8121131113)) (node (node (lf 125356406571173) (lf 109961766567966) (lf 125356406571173) (lf 125356406571173)) (node (lf 1468220762355195910) (lf 972885282054144068) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1826975) (lf 3293443)))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 1106053) (lf 1106053)) (node (lf 7046832137) (lf 109962840309806) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 1130537660177088582) (lf 57729259986953) (lf 57729259986953)) (lf 1990891)) (node (node (lf 13624270987) (lf 3440973) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 6051207673089068548108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13429720636300764741676)) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 1130537656284774412) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 9076590807967389319204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618513076)) (node (node (lf 1269899) (lf 1490998) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 1044925283906158628) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 9002983993249698086980) (lf 1827019) (lf 1827019)) (lf 1121531563521933528))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 9150548929844295155764) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013063) (lf 1130533263338471512) (lf 119311039013063) (lf 119311039013063)) (lf 16443613413)) (node (node (lf 95118293049477) (lf 3293529) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 698140414741495816) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 6051198666989325418510) (lf 53331750395977) (lf 53331750395977)) (lf 1957999)) (node (node (lf 1543675923) (lf 7527046280379342618640) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261812) (lf 1130537656418992142) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610110881991) (lf 9002893903664964468772) (lf 122610110881991) (lf 122610110881991)) (lf 136905775538391)) (node (node (lf 10551960982613777399822) (lf 1671244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575601) (lf 1044931880975925296) (lf 12953575601) (lf 12953575601)) (lf 8389369933) (lf 1139548161054703804))) (node (node (node (lf 1543626759) (lf 3522861) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 1108015261108060268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908967)) (node (node (lf 9961448981879765196806) (lf 3228009) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447589) (lf 1130531058946473992) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724066449) (lf 8560262105793049591822) (lf 114912724066449) (lf 114912724066449)) (lf 111830139851395719213236274)) (node (node (lf 10182981059645553156114) (lf 9371909838938003128336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 2056371) (lf 1130534358286712852) (lf 2056371) (lf 2056371)) (node (lf 53332287348821) (lf 8781623046772594769956) (lf 53332287348821) (lf 53332287348821)) (lf 9372058511608756486326)) (node (node (lf 1008911880251736208) (lf 2080894) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907840344261) (lf 1044936279022436408) (lf 125907840344261) (lf 125907840344261)) (lf 6510338079) (lf 8523817025))) (node (node (node (lf 1140924421) (lf 3547567) (lf 1140924421) (lf 1140924421)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (node (lf 100344827885064449117683724) (lf 7231952413996934955016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 136355080093896)) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579666835947542) (lf 828747552983023628) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 64327403610133) (lf 7305649325995941199894) (lf 64327403610133) (lf 64327403610133)) (lf 112434676557187076642734132)) (node (node (lf 10256777044239291965446) (lf 112161729380396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 1062934734277804054) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 8707746009480191049784) (lf 123709622493385) (lf 123709622493385)) (lf 66528306077753)) (node (node (lf 12282355847) (lf 7822230229749414133804) (lf 12282355847) (lf 12282355847)) (node (lf 14430052551) (lf 1062957274601717828) (lf 14430052551) (lf 14430052551)) (lf 12986944728738600517712) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 100067638165556) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1044949473161969744) (lf 57730333745221) (lf 57730333745221)) (lf 7852597349)) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 864788446912544912) (lf 136354475212896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730767) (lf 7305649320498383061004) (lf 16040730767) (lf 16040730767)) (lf 139104127639725)) (node (node (lf 9731940489) (lf 86871082516496) (lf 9731940489) (lf 9731940489)) (node (lf 8120639543) (lf 738675560569667598) (lf 8120639543) (lf 8120639543)) (node (lf 9003002017000365523092) (lf 7969822192339821985828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040562678857908)) (node (node (lf 10478164998020038606868) (lf 1572928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 1107975678689460260) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 8707836094666878156880) (lf 2056403) (lf 2056403)) (lf 1121531562716496056))) (node (node (node (lf 13221568645) (lf 3490079) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 7896107283534492270646) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1130538760896692312) (lf 119310502125705) (lf 119310502125705)) (lf 16443547813)) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1130500272620437512) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060552) (lf 7231862345302922264590) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1648378493627318318)) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 828747553519894548) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441649815) (lf 8560181053094384680996) (lf 119311441649815) (lf 119311441649815)) (lf 140204444672183)) (node (node (lf 12953313437) (lf 117661971955796) (lf 12953313437) (lf 12953313437)) (node (lf 12953526449) (lf 1071953478740197424) (lf 12953526449) (lf 12953526449)) (lf 15101305037) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 7822338331533634011208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 1130538762373087342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577781959)) (node (node (lf 96217938927759) (lf 3178861) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 1130534357481406472) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 6051207677487115059220) (lf 5839167571) (lf 5839167571)) (lf 16577880275)) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 738675561106538518) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526963769431) (lf 9003056033251550101540) (lf 66526963769431) (lf 66526963769431)) (lf 66528440393817)) (node (node (lf 3557138469) (lf 7895990175650529263644) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276964864197) (lf 1071957876786708536) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15101321431) (lf 8389402689))) (node (node (node (lf 110510650499205) (lf 3260741) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452239) (lf 116561923440716) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 7674728314962298044424) (lf 121510062301381) (lf 121510062301381)) (lf 7315742795)) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819308727) (lf 891797947766325260) (lf 12819308727) (lf 12819308727)) (node (lf 102762974726248130400632852) (lf 8781388851895389683734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213)) (node (node (lf 118209782210711) (lf 136350985551916) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 1107970730551590934) (lf 16980091061) (lf 16980091061)) (node (lf 1117015867454570708) (lf 8560226100085774745656) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8120901689)) (node (node (lf 15436529838) (lf 109962706092076) (lf 15436529838) (lf 15436529838)) (node (lf 14430036103) (lf 1098986071620747332) (lf 14430036103) (lf 14430036103)) (lf 1013431976714764496) (lf 3211529)))) (node (node (node (node (lf 872488965) (lf 3211543) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 7822320306140008218676) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 1071971070926241872) (lf 57729796874249) (lf 57729796874249)) (lf 7315693605)) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 139654620758136) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040648847) (lf 8707601870102859120652) (lf 16040648847) (lf 16040648847)) (lf 130307497500845)) (node (node (lf 14026940557) (lf 112159850332176) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 882790748645785614) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 9002839860469435924516) (lf 48934106488855) (lf 48934106488855)) (lf 69826975031351)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (node (lf 17114325175) (lf 882802294390292528) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 9076861052532334362712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827))) (node (node (node (lf 11074183301) (lf 3227941) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1130534363923857512) (lf 114912455598217) (lf 114912455598217)) (lf 7986815079)) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1130511267736879112) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791027728) (lf 8560027918612425900046) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 140203773485231)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 1130512368053829652) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 7969930278730879074340) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421719)) (node (node (lf 15101075615) (lf 138552693194836) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 1130538758212337712) (lf 55531042086981) (lf 55531042086981)) (lf 16980353237) (lf 1148555360443678910))) (node (node (node (lf 1171591) (lf 3359031) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 116561655005256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 9002677715489687502856) (lf 1679563) (lf 1679563)) (lf 7047274569)) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 1130538755527983112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 7674584206371291693076) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 954862087049461892) (lf 112160655638556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 828747553654112278) (lf 8389140541) (lf 8389140541)) (node (lf 12691900407449987498056) (lf 9076870031144286797860) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8121147449)) (node (node (lf 99517413499013) (lf 7822338307344378200092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 891820488761327684) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1827031) (lf 3195139))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189365777) (lf 123158993305676) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 8560181037701221892104) (lf 130306960629957) (lf 130306960629957)) (lf 16040943787)) (node (node (lf 10035244958226898321416) (lf 3228023) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282388631) (lf 972862741059141644) (lf 12282388631) (lf 12282388631)) (node (lf 117112149942421) (lf 7231916400593078714404) (lf 117112149942421) (lf 117112149942421)) (lf 139104933028021)) (node (node (lf 963870385950048390) (lf 105565196386356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 828752501791981604) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 9002983986652628320312) (lf 761931) (lf 761931)) (lf 136905775554745)) (node (node (lf 3825606693) (lf 116559775957036) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964805) (lf 1130517868967493702) (lf 48933166964805) (lf 48933166964805)) (lf 942183) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p27578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a72770cd331a863b847738d149ddb18ac6924ee5809a147c77283ea9dd700e408e819b011608dc0594ee9993200e40cd815a9dcf01343278e0703f633c417582fb1a923a0c2918ee590fa220c48588e90fea2084039800502d93b8e00c80ba9dc334cc026820b1a06193c0fc8ebb04b2351433a864507d23a7644288b711d61ada6f4c64d1bd210ac69280251d3937a61fc8de91c4f13a47134edf8cf21a9a76ec6270cd13b6e17d81fa9db300941e44ed785d607ea713c4eb09de34947138cde9dab209c4184ed3843e0d5a768c4610d0138d671a88728e5306940b047258e5217fc3924ecf8c9a1cf43bd83f91a8e10ac6928ecd804a3a7a765c19b02c13b2631487129d7f010475f4ec78c9e381a762c4e90a0e0f246924ec38c9e07ea760c01d004a008466f8d250a0e18ac75fc44107b93af6323851d07d53aee1348dfe9d73340c13481f8852f0a5c75bc05918c90a5e074804717162e24108820f00e2345468183b700ce017c6998cbb01d6326475b8751052e0cb275bc6411d473a8c3304eb583363ace00780170a0e056a758c7671a8d0a5e0f782f705ea0a5c757c243046e0d5a756cdc310fd3aae00780170a120b640af4ea98b1e1212728ce5110e13a9e30786c89d4b003c00a86151a8618641238d25090602da751c3e91d4338844654e9f8c423a7627583c88e2306743884549885a38aa2a3c5470b1a152274dc4db0a893a6636886350c213a5e27683c89d2b014c20085231d273a0c748ce8702d93a3e31a85051c593a360cd8e469d170edc0e44e898046007c64c4e879cd2220a742c51f133d3a0e3238e818a460faa3fec8b70ff939fe02b807e9cfb195c02d83f89cf718a43c3866c9cf318a43c4866c9cef013c043800c8d5b1c3415686ac9ceb00d4739c05b00fd39c6480880a9cdf14dc1fc4e6d8026003c0bc4e6b8da21dfc3a64e6991d22082174c44d01050b96174833b05c9399e2ef83ef0a8137060338dc09ccb180c39088c3121a23f26e6c3a31b99398e21e8e618c56199a0c0c03100f2005405b417d8302005c0be4e058e6e381272fc03b03c91c5e22f84a28e2304cc0ac46ad8e2e182438846a98d5a181c354484d91de2132047c4a90942023c073484f90de213a12fc21704bd13fe27f859e9cbb19e43644e5b811202ca72cc39d074207f272bc13302f5395630286070d91394e31884830d593946485887d07d1393e04480e69c9b022405b4e4b8cb207f2238c39508e1218648488609c931d2c3a483070a85391e04480b49c8b063c0c480b49c87137436e4e419c7a21fa71fc8cd1c7b243447a4e3b91d223da71cc6550c2114b609d852d09cd38de32a805903f138d648687f69c6738844494e3190fa242c3fa4e2f883e101c561489f9212227a716c4431c5700dc1ee4e298c221e8c36b859e9c4f01041ee4e258c9219a2711c90b0fb53886485887c9237162c2ce8486922f248c48d8169122d1b4e3d186d29c3f186420983c6847308e41ab46d38da6167a384c7090f613876099815a817b17a41d287c2817302e400880bc820312cc08047478f4217843a387c09c370e643d0872d0f811bde38286f70c211ece3d083990bb61f0432883710b721ecc70cc6791bf915fe2ed8e1488e30864147827888df11bc2bf84709c2f1e7c2df86fd0f6938563d083990f85149e29387ef1065384e5278a9b0f962a62708c5c30f65383e23087a50bca1af43e183450d0137f63cf87b10f661b44317861082bb0574009816299a700d4668c637199b0b5c0f540838106003c0404ccb80ae02023f0c00d0fc21f7a664c0011bb9331e32e87510cb633246658cd3198e14fc183874d0ede1b446684ccb8ea2196c3bc876d199a332c29f8dfc9c1b0e8c3e24e0b8c560f5a704c62d0cd5381e17c81fa9c0b0e7c6db481b8cb607e23f4c7e91035380e218866e9c0314d41fc4dff8c9e07e26fec3071bcd37ee0e885bb039137e638187949bef10c46fac64d07f1333e020815e8fcb1f94456855c93531ee44d44cc99992333c3b18cc699931d943b08cc88f8b1e843e2486391d2218a6f9c043003537c61ef84c107b937be2de859e9b7700240008dba965b243440b48e19216238247cc7e911f12cae5968b2b0b3d37b631c804307b537ae45b88789b7705446dd855c907b243441e4de98a3615726f3c6d10e99379629b842f07f1210e276899c8fdb1fb44214de3803637860c780909bbf099413183569bbb15746de83c89bb723a44564dd78b6e117c26184869ba312546eb482f9ba220ba6ecc7a10f85375e24982789bab1e840fe86550cb21f126e9c65903f5374648988b89b9f2e9c24a8ba29b9b1e842f286c70f85372e32d81fc9b9321d4402c90110092066474881891b7240446d4dc78b6e121a6ddcdbb102d37163cf87b29b8724344394dc18cb607ea452c9131149229e41388ba9097243c42547ef8fde229a6dac36f1b6936fe2ae8dbd90e636ee48688aa9b73216448488289b6f1e843df467190e62434466466f8cde18143384db58432094a3f8c7f1102a04026d9c86b104f243c4134db18da21c426d7c4d70a4d36b6154821906e60d5a460c1850b66065a436c63507b91fce3f9886c8fbb1f74460860290a723bc4294851922621426d5c8691b53244c4174837917e20da488c9131221204e413890f1025369e34083510b3d) (q (ReplayFast.packedGroup 6 0x9cc0748b8b171201ac1058d031e2a37fc6e082651de234fc7658e9d19e13b2e1758d490bfa17e40b2852106121c9c15482af11f6241c48588671152208c2ae816d09d204bc66f80391d951b961838dc08abf098c139864d0c2619a224ec4350cd9098e24e87511a66013413985fd0bf23c2c69f82630f061e246a48d471d7a1474442887d116e242c48288a90e42157c2ae87d10dca265c192898684c73c5c68a849d1a660134074820b04c6340a785c49d04e6184c3c38d470c3618846a18d2508823c5c01e8f0a9ddf17f42fc85231d060bb46f4c8851dde1c9a473c5070a123c1469247bf85b2142438946e984b21ada24ecd330dd2340c026849c8dd3013410580f11a2a32ec32781fb05f63c346a4448185a20b2c1ab427389021d44035806f11ce1e343c187891a7e35246a3819f1a6619341398d030c9a381c75d81fb19e2351417585210c8637a2139cd4917160a340788cbb03f207ec139827706461efc6a287b91335067e3c18d490f12351c366878d1a7e1d445c58ebd0c8e147443f888510fa243445b890b10e623d448288a91d3e1c842ae855f1a4a13a427787d10f92337c3748041056e265c0b189cd0766067c3d848e781d22e2c5c48d150416340c3278f0f1bfe07ec64c826511ce3a7617f8e9d1bbd3c7622f84a691cf34541058d031d76351407484811e1e3264035806f04c634cc78a8d490c86193c0fd8dff04ca3bc469f82eb04b21d4467883090a420ac46f48d470c5218443dc86730e4a240c47488e70d7537a6366872711fa23ec486890b10e622a46f44ef1886a1e047788ecf8c4e19aa131c64f03f60bac75d8d451bfe098c13287511d9e191444288b7120a1c8c69f8f1d1a9214747764f1d97162e2418083051d3b3abc74e47238ea21e043c38d491a8e1ee436687229ddb1ee43924de99bd23a7c7764f1b997603ac64c4f1990e613b448688ab0ac112062408f179e1e3262789c6750d1d3b26334866f0c5611424caccdf0ebb04bc0b642d3856e0b441698cdf1a8e13c40978150890301bc03580e917162e2432781f903f60e6c2408d031d76098c6a2849d1dee34944ca8d3f1e2a1d7417f8f1306ad1d766a4864305d62e2c5c48cf10a423b2417a83570486068405c8465078e1d743dc88791dde1c92764ccf11a9214841758d1506121d9415482b11e2e21e443988b7121a241445587270aba1b347644f179d3e0f24764cd4709d23b2278ac64f03f2098c0fd8b8b17120c14789c2431d3b0ed414f4995886a380473d83f90cda35246a3851b0c4e190c3668d430cea1d4c3dc8e64893b3aec6a2864f03f209646998edd1d9e191474e44818c9e07ec17581f9073601ac5c58b8904160a340788d151976381c17d82f5011209b46788d4906ae0ecc7868d33132a34fc24e852110e2242c40e816d025a04bc240801a932b10d44ca4f0d8c9e07e413b8d450c86096476e8f0d1d3b3a746a14f11876e0a72737c64d086a39ba787c0f701d6340c65d86b584ce37fa24ec0890c9a34fc35a8d25007a10ac00d83f9093a138c2a24f0d8c8e0fa2785c48307b53c262ef859e890300e466f44758c56110401e83db07ba120423a84fb0b3e14c42f8857a8d6b009407b8c99078e0f2423284ed0d6a337a700c64b086a3802773c6450d6d3b3e75d8e8d9a8a23b632283e88d6b00e407480f11d1a32ea045cd410116184c7848ecf0d6a23b46a146b59d9e3c2430d8d470f12345432786b51dce34ca767cf090ef63b3c6a3861b1a853c263098f078c9e19a2782c6211a8d3c0639686109d37013475e46d58daa0d5a182c301060a0d5a045cd410116189c7808ecf11db23b474d8d149e0710ac3354e9b8f12351c3c68d3f1a92193c0fd8e0705d633c47728d331de6349421583f91c4e177c74d899c9de7012c7794ee58c8e3b92476cecf1a921d44313820b1a06193c0fd81f91d760bac12c82671a8a19ac65d864300923b9c699842b1a4a009403987ff10ce23b448387b90e46180435d4ecf8c4e192c3c087831a7e34547738d3303f60c1c7678cf10cd621cc025842b121a34943fb802500e53c060458eff8c9e3b72461c90d1186180a11cc6a30d4e1eac11c472b8c8e3a0c29188850e563bbe45b89049dc3192c33448f991f221e2768c90b11f5022e7708eef1da235243268d4303f607e4175839b1de234fc35a8d151c0e0bd467885210116349477ec42b1df718ac33546b58c9a07e412c8d490416340c75d82671a8a32ec02486b51a4a3be6215862b1de91ad63218675004a01cc3ff886711da1ee435a4ef58c9a19aa778c64d1a862e2c21a87870f1a0fe46a385370f4e0c2419d87af134d3b463268b8b0f0634541058d0303f607e475d873d0e62098c1fc86651da21842777cee11dde3bc46a48ef71a4a34fc3268d4303f607e477a82eb0736345470382f519e214840454ef18c9a3bc40fd4ef78c9a10ac730408b80962e2c5c4802500e61fdc3fa890d121621cc40e8e9f078e0f240b68d4708da13a4276812d1932337c01c82d90036058404581a506ad3bd60fc820b1a06099c65d80491dea19a2778cd3f060e33c40258ef11deb18ac3148d251a8e3bce0128e9f1c6b38d40394ef18c9a19a2777cee1086a19ba773c04d0416340c0fc8ebb04b2099c6a28cbb0c8a0fa443e8881121624043fa880b00e6000c0654e9d8cea) (ReplayFast.packedGroup 6 0xcda3acc2e51a8e0af43ac89888f8719d439388c311f902461fd807e80d701ac03380908e270edc14f409180d60164048457d89da00b40a8447591ce38b469240919a82024403542379bf607440cfc5d90bed04c63688748812331940488d3300c633c411b8d3f0a3e04c43c18547138504c60318cf1046e34fc02f8cbb0122193c6998047033e147c5c58b89026203040018cdf08ea0cac19681f705960b441ca825906ae09bc6a2853184e623b223ac2eb05f63b946a4423781221e34760805f1976018c678864f1a66011c098819f81d203c468183b7065a07bc788413197162e2403987ff10ce221c74188ed1a92351417d832b065a07dc1b6839504de0d5c16582ad19be1d3428d80c1804211d2048c0591a2a319469980c11a7e011c0078017002a018c02f8cf119761c4c04880e901e203ac6818c99026220740cd845102b60f3405a41319a66147c68a8cdf025e04c46a48e9b05da3a42098ccdf1a2a2e2c5c4877b046e351c17282bd0afa2612048c7511a6634fc6328091033e35243bd8d47026211443e180211d12337c0cd815b079a14c405a47c38a3e11d2389cd3318ca03043278ec88afb177c2544531823a140e1058d0288eb28ec03940c180c634540238cf101821d443c087871a92351c323852305da3a0c3668de88183017c65d864f19e2011c0078017002a2e24060847501d203c40758d031932066c75a815902b602d405985030a12090c12382e1090a0d0c154858f03ee06d414781c888eb3b0403987f70ffe243443388731006221c4768d45060a056c0c8819b1932021c04f80a10446119423a84411a4a11b46a186271dbd11d648e81c30af90c164738ec48183017c65d8d151d82011c66f812f0e2601cc07880eb1a0632644d380e9025e017c65d864f008e2e2c5c484751a4a08dc6a288ed10fe220c48688e90fbe205c41080c103ee09941828d47057a13c40a843058c9e1b443a6874b0a621f0a060c04705d605ac060800c846f193c134829d053607dc1da823706091c4e32780470fee1ffc486886710e6221c7418d49146e11046928a3b0a361c4c2748e278792291e2fc83e894771ffc433888707cd28de3278e7b10b5269e6a489a18a460bb4749471399be1c4c6a388f58c4222b627883c88e2718a436887130e1a1d34154837705bd20766998cf11a7e147c0748047001e0054327805f197603c40758d0319323bac0cd80b50166090c123881d115a35242a38e9b05da220c51b88e903de208450680c302dd22b66a1864f17162e243bd83051c22351c0fb87a704d211c451d8313148d20766a18b8b0cda1ddc3148e111a8e0b163d38a70833f0bb477241318a3e389c2ae88ab115a22a448688e9121623d444187fb103a0fac03985f90bfe0014376830f02d9024631586291a4a3bcc6a3406b9a8201ac6328091026203a421c8082826302440358c651a820b14763806b18ca350404882c501d201e404084451a4a00741748d3319e2014c09887891e0a067a162cd3301d234541628cf1010201e42268445006634fc69289a119bd0b160748053010201e4761844d088a00cc69f8d2519be147c16249a18c9e07ec17583071a92191c28e853b8eca3c2a162c7771e0502460358c651a820244326843907f2177c162853b0f1a1e0c7638d3f0a8a136c03f8037006634944218cde8a770b143a8864d08720fe428d8d151de239bc29f853b1a7e352403f80370066349466f84ed133a157442d85110e061bf445785b51302269c45b89a1061e24143e487249de30b14326843907f2177c03f80370066349466f885b0f0e1dec69f854509da136c4ce42c5887219ba048c06b18ca350469980910ea20b143c687830f1234fc6a48d470a3a1b347788ec719e13bc632380531d06221445b89050e4e3b0e1758ec2858b34cc1628ef10cc611342228d3f1e1a3492787c03300f114664c185158a2a161428c4f0d8ea207ec17583071a92191c28e8f0b19be00cc03c81f904b239840858c9919760144765c0871d953c2e276802d0aba22ac457890d116e21cc48283c90bfa1c9a778c2c51a2a3bc469f8d330c9e07ec03f8307006e00cc6a48d2519be1474276899d133e136c28885830a813bc63a887810f0e35246a386cd00fe007401b80331a4a337c31082bd09e20f2447c86ec858b34cc6788ef1089a34fc28f866303f60b144e14f03825e13b4458c16d0aba208c43388b09de333c4699864f03f601fc019885b0f0e34fc1628e8490b7337c68a8d4705ca0af44c042c58e7a151a048cd4100d631940488ec7058921167568e9e858b35040358c65012219bc22681319a6634fc678851f00a63504035830b0c9e07ec17582fb1a92151c74189c51106084c3ab88e9108a351c41088ef02da216c098812f058a337c16c89849d9709cc75e4dbf87d209ce06581739ce22202048cd151cc209cc678866f089a34fc6998b890c9e07ec0fc83071a921d9428e892700ee27140b9801b01a2087404885950b1e1502139ce610cde34cc139844d1a7e147c3278d151a7e3264692802b0eee19a43148d4709d636fc74f4e9d823201e2730c031022e01e22afc031022e01ea139c64f088a3982131c02d09da04bc1e4816d10e2022e485881c80d7350404582630c9a09cc309806b0abe1e246a386211e063492035cf171a2a157c3a882630c9a))) (q (q (ReplayFast.packedGroup 6 0x7e41338cbb04d209641088d151b820bd417588d919e22e2466f812f010a0fec20d807107f2349428d852f0a5205b4253813f1042118c474801b101a00f4065808719310216632806b0422345403788d919e204bc01089851a06019c32d81f904ce32ec5c48b8b1d820ec41348dc105d6099448687df0182349421483f90a5e39dc00684a71932021422f803d0486068405d4265825e00843fb881f00e605ac07480eb035207240d08c98818301ac30c8c650042084468a89851a062e245c580670cb63b041d888d919e221cc40b83c905a613c4197878b1a8d01be037806b1a661904632840f04ca146c1f588811202202c43e890b0fea084468a80c100c6017c14b8547197601cc764800302df096406540c180d631941088d15130a340c423854705f239ba037c06b18ca084468a89851a0601bc22b408f8e4e17f4330406f8182337c0358d330c82319420782650a360fac43e890b0fea01bc14b8073004a3a2475a8d2480df01ac699864118ca103c132851b07d6220c47488211102240440589851a06023c001800500de05b417581f504b2099c0658cba811f319403580c119be34cc320840f04ca146c1f5888311d2208443e890b0fea21fc4868873130a340c18282cb00e604b4074808f197603ac774408f8a36099c0fc81f50caa0bac0b781a9011d0a5e14b8c648183319403582111a2a261468180c108af3a34678429780be0a5c78d42cb80d634cc3208c65081e099428d83eb110623a4410816d05d626147258d0284cb01ac6328d33081e084468a89851a060b2c17c806303ea2854440890110162614681806b18ca018c1088d1505f207d41338cbb04ca09645c58b8902fa05fc0d48019002604e40678ddf01d203ac64c8eaf034202ca165c06b18ca34cc207865d19e2115c0358cf10182337c63282111a2a3a947558d470c2e005c699840f0c8226146818b8b171238342838ccf05960b446ef8ec91a923a0c3aa8edb910a22dc46986609d930bec761c65903ed3836632806b19e234cc207865d08a6267c70685231a913a96678806b18ca34cc207865d1d4a115e22b8d3e9d8307ec0fc82f51bbd058e168819d02c53a96632806b042234540608cdf1a66103c4238d491d06220c47488210a4619744cf84530a0e010475281f505d605b4096815f064210944e24ea5930a3adc68140c180d6319469982111a2a26146818ec100be03046a482fb0cb23a940fb40c180d6319402f8cbb081e148c06080eb052e3262706c06b18ca084468a89851a062e2c5c487851c193b06632812f00d634cc20782111a2a261468188471a923a0c291888311d220840b682eb1c97392c0fd4ebf91762276487889c9ca7186474b4db39b660eaa22bc4571d09142e1238e5289ff142c27f4eb784ce3a9613484a49d1b0be40318e6f9c0e392e0fa865504ce1292706c2fb0cb21d340fb86d91bbe0ec41964d4180c60c1c7254a1584d23a3214bc0e9130a340c0358ea5052d265632083e881bf037c00d49938a3e0faa4c2cc65041e01aa47dc2fb1b8123de0258cf111b30be46e048898eea01aa423c6591db520763dc89ce8a0735146a4806b17161ef43ad87b9153d10963ad806a88471b1c706421380ca39ba040c0650a7e0fe2035c50306163504040864d07c201ac1fd80671c0e0fe40fd8e790bbe0bec6a3881d0426211c4378889084a108c2a684eb0a8a136c4dd481d8a063504040864d00d60fec40e878d1a7e106446c46019a8e345466f82e50a2a0af450a45198d6e180439345039a2a020403583fb00ce140c47b88fb1a8e261466f82e5057a3a446a38d3f1a4a13ac28c498580ce28da47dcd410102193403583fb0c5219aa47bcc651a82140c69f806b08323b023e1c2eb1b81140e40e875101023504326806b07f6019c1fc8d150f0e159c6a3850318ca3a4451b8d2519be0b9415e84f11305140e6a0808100ce38046a48e6f19e20bb46a386cd0c9a01ac1fd83f90a52177c28d804b0a06351432187270f86241c69288671006208c4ca47c39a8a351c6a486cd1a82188447b87c30c4e350a281cd410102019c75d850291ef351c3108d490d9a3504040864d171635143de86430f72264c73286730c220ac436e47c38c861f0a391c7b90d71020604087231d6d236677d8d248e472074040800f1a6601ac1fd8d41081a100c69f8d250f1a1e043c3862b10060f7468a8d491a8e337c1728567057a2614291806319e1163e48688d8810334cc03583fb1a822074040878d1d7d0206699808100d634fc1ff8d2507f610347488c648953117c2cf40819a2a20746998ec301023192252c4a50b1e12a2040cd410c9e35043c08d490f0e351c366875100d60fec0fc81fb146e0bac66f82bd01023a4c1f1c62109e21bb2040cd410f0e351c03583fb04b21e046a486cd0c8e1d4447b88f311d2242c40688fb0e461c9c6a2851b0a460f8c13b8cf1010201fc65d80e90026033c762c1a902f53b0e0358d4108063b06692862b0c9e01ac1fd866b1a813afe69f840d07fe3194749cd251d2300dc03f4dfb8246020a6f4c0cb100f242c40348e59202239251dc2290c3a11b47894a37806601fa401c62b10051d6666f87591a29023e2ef808e934f0214065491d821601ea47ec55f1931239e0fc886581b6020a40ecd4100d60fec33748038a0e3afa19bc91310ca) (ReplayFast.packedGroup 6 0x1ac1068eb881af01bc21b8d3f01ae196c3e1806b085a34941fd8cdf09da202c439890d1156157428d82631a7e349466f84ed018201bc035863f0c7a35246a2832f1a820c1c36386010da21d3a131c06b101621e445b88d305a6035e060806b0ef21d843b68d151a92351c29f865705fa39aa060c0c11a2a01bc678806b01ae014c0278d331976196c165825780b2099c0fc40d7818201bc02c80d707f63a4c060806f00b2035c1fd8a3700d6030468a806f012a095c69f87a91a921d8c67882ed0cb6016406b83fb07f2146c66f812f005a05b440f8823121a219c3ef89070e4a098c65d8e7711f9098e03787a91a92127c3dc8d4484af01bc02c80c101ae0fec03584171d250946128833d04ad06862c384a681a31f4451940c180de016467880c11a7e034404a865b086e07e451b807f010609644328cdf003a00c40748cbb025e326404380cb101224343ef8e7681a301bc0608d3f00b233c4029804f1a6632ec32d843711cd03060358cf10182013c65d806f00b2014c699865b03f22e2c5c48dc105ea0bdc136835705d60cbc6a485210ec221941fd842d01a2349466f8619199200cc274816281a301ac3b0863f00de0fec2168f0b1a4903060378059012a196c0fc8dc105ee0bd4175832f1a9233c4290806b0ec218fc5c48b8b04c60fec2168d250c323c0c66f803300f2030465d8e61034232641ab80870056087400d8661025a2082060c06f00b233c403580d1003604b433080c102d921f674f885b9b7a1582168c4171ca5098e04a82d100de016c0358a3700fe337c01b8d250c32105c13142d185a201ba410c7e111990b4628d85211cfa352206bc06f012a016c06b8d25006e10b403f40d785a2025432d806f00b607e413380d71a7e32ec678806f0b9201bc035801d006600c466f8c99025e394c73b8e2310e1205e04380ca901700b472947bf8336056400c80b281af01bc04a806b0f5235243ad806f00d602543d48d490c7e10dc02d865b03f201fc0418259006203a406d8c991976021c065881110ce235406b47a9886e14d473e475980b21722390c0570b9114b61cd8dac84eb016471b865504de09d439042458266091206bc06b01ae1982212c2691c6d035e037806b0c2e18646a38e8f1a49025603580d7012a1dcc69f432f80b2211a04ac09501ae1d4403588891a2a10946a48eb10a120b64368815d1b621efc1be85c70c0a181c6fe40d780de01640358d3301ae34fc2058641065e211c6a4851d1d7a221445b88d3120a19840378059108e35242fe872705d614b223ac65503f50cbe0378059065e0252122c30702fd035e0378095006634cc06b83fb034601ba06bc47500de01ac3208059048a345442380d71a9233c476d8e828e4307ec356c2f506ad0916037805900660912197c033065e1ab223ac06f00d6184c30c84748d5b340c2e4c12300f1159622f848a82d706a41f48e8702d50c1601b84431cfd025604a8cdf00d634cc320806f00b2211c6a483051a7e102c28e87611d7a221444188b711d2234c48288210a5a0bac17c875d19e114b60378059108e352403581fb0caa35143dc86610bfa1c82182c06f00b234cc035830507f61004749430580de025402c88471a9201ac699875b00de01644238d4900d6190406b8cf1060a3a0a06bc06f00b201ac32082f903ea07ec32a8d4501ae146c1f58305910a22dc46983051a8e115e30b8660860b01bc03586411d1e3494169c6190cc1035e12c806f02fa05fc0d4801300f203a406b8cbb11da220473880ce812b34cc04a8d3f00d634542058cdf0c8201bc02c82d31a9219641828cf10a3e0fac44188e910423b5c3ae430599be34541698d4900de01640a342d380d61de4205851d1d7a21f448588a90aba13b4692806f006e01bc02c824580d601e409182ca812b0254035806f1a661004692803707f6068e02c807e812b01bc1698cf100ae34cc0a380951a91051e1838dd2812b01bc02b8cdf1a2a0c146928e61193200b403586190c822e243b1832f1a06048c04181a30a3615b42b283eb0eb2249c4de887f121a21cc3ef83c708da025404c809b1a8600344b289770c5e051c1228989034e0b7c3d486ac834701bc02b812300f2004c7308c99005a01ac30c8b8b171205ec0bf839d03660bfc22b887f121a21cc1e383c908ca11b427484f11a86351c31782390c1e19f433d852d06ae167c3d585f30346172222bca1511da07e432a8d44865f01ac1068d14860b01bc747844310b50b4e68a8cdf1a6601bc09789a11a92016416886591d6e07e2168cd1500d60b2e1068d02852f1f8443f42658efa379a060c08b119502162ca854a80df01ac63282111a2a01bc02688f71a6501be0358c65042234544c28d0317162e2403788d900ce196c4238ec1010a030466f826505a206740ae84db0bbe1512132c0c119be319403582111a2a01bc03388471a92021469f876111b233c42908421130a340c32d8dc105d62e245c58ec10cba0fe422c804103430b440ce816302b213a409688b08183319403582111a2a01bc03388471a92021469f876111b233c429089851a06196c0fc82691a8a3704175875d1046219c4838eec810b2614681806b18ca01bc033865b03f209a46a282111a2a2e245c58ec10762211c6a48dc1010a0b441978e05103902164c28d0300d6319403780670cb6)) (q (ReplayFast.packedGroup 6 0x3462678c4671c3d243e6788437121d33c669a842d1a4d337e3ba8d168d731edc43888e10d71332e276855c915715846de83c4915300b42768561115622a46e18e211c4d028607780a08973117c24240a1810e00ac23480c9014212e40d48191199317ac0e54cbb9022009c66d4c9980ae01e2632c5b908c52e2e2f6806a942b185433049219016248216cc2d90a1d262664e84690056021c0778a15131213a4276880119c2028401981911c392856077808708d2262450a4a1b805a021c2348a1a948f3c644054a1b825e13b43e08a1590e20f124c4c8070f8203240968ec49243204464649138a3e248a487c4431a45059e0b387e09203066c274815c91fb16dc24248f789de2482131c0cb04c60f12476ccef19da323c028808708d222be48980ca801b00344d148639a0e33fc4c48c90902300ac47b476b8bda12e22bacd4b0a4235621d4c5e7073a06d2006c00d00d60ea4478890f0c56291a1d4c901171223f2006c8110aea01ac02c888d11da193c03f8a371cf607ec00e803700620bac50a8dfb001a0c763c6866e801b013c50d88af07fa336c6978c9519fe04bc15e808707521dac18e8863001922be0278c9719ba34ec6918087025e0af427888ae91db0164446806b1d2223b2457c8af02a112f625e80ca916700dc31583da9133186c3d386ee902301ac4598037034512f625e881111312e2601b8e72948f219c2524a1b9a260ff46884a1980b201f2157c65503f6006c157813e942b33bc1fe8cec93433ab41f5499f88be121a4c4c02b11ee19047284985991e33d46778ced0c8201440158e5111ed25fe28f85211a7924163f18874916722cc02d8df5120a349c2098d4a92ef323c28f8c9a92cb18c42b2486d8a1a21b2473c8e71a421d8468c48f180b637d2474c5e9036923562ed85f68af72e145c3859e8aeb01ac02b8e7f0026007401b8031006623a42bd817b0352020c07485751bf606ec4938cb3195e0b6c0a3864f196a331446a8cbd1cf623c2493c051028e193c0fc8259019e20247388dc311020fa42fc86471a62328c23483c6922720247388dc31102177652383c68aeb020c0748e7f0026015c0bd81a90af623a46fa8033006200dc00e806b1972325c6918cdd010e11a40de864f03f209642ba83c510e2201c066457589d213b42ba8d348af7015c4748df51cfe00cc0188037002601ac459817b0106177409181bd037615ec3c6878705ca01ac48983fd1a22336c67f8d2f07520af44bf491385ca01ac64b8d2319ba344c6808d3b08d20ea415e8717143517762c685830bba15ec2ba87870a2d243e65c83fd196d242607a80ef192123a604180e900d639fc01b8031121200744748cbf191632dc23488f7121b21d43f184ba92171f0443848e9810603a402b8e7f002605fc0bd81a9121601ac01b8031121200cc2528123028e0be432a81f904b2231402888e9019e1904738888107d123164628d129217015c446490980ae223447649079a2211a464948ed91da34dc2098d22920b10742088d289207194c1fc4901997e101c65c48fd997e104c65b48f185ca23c466148f788d2387a478c2bd07522862477c7990da21e5a476c40707fa34a2474ccbf1ab2327467080510c8e021c01383e91102221c73880c9035205ec09687b491cf1d943bc8d5891ab14744cf48c98b1a165425148c7828e331245ec8bd1a092316680820d1a6d22fe1068d04917b147468748b784d222d632a81f8916722cc69a83fd1a4d22ce20884051a45222e2c1888a9163176438b48af9032003244bc8e50d6d223632d83f89117161c25142398c5e08e2444c6591c911efe01c87be8e57014c3954885881a3a1243cc0531ddd21ce3d28da690df00c474e424580c60912433c6490cd51c263cf87088f671ecc2bf4197830a065a0d5c187035506be0c381ae833306140cc4193830a064a0cac185032906b60c381ac8f771e6c3dd480b882e202a41cc86f107120b6437882c90bf22fc45e47b590ce1ed2408c86710211ffe43387fe8f7b22dc3de4859916e22ba411c8b71109203e45b880e902b23bc40a482192122162367c90f0d9d207e487888c8f87244c3e147eb9226217a3f3c8e912051f8e480889688bb242c22e47c192161f02367c8f10d9d180e46486028fbf231c30147db918a180a2c0c8b50b011f0e459858088bb222c22e400d8fc600323e0c7db00191ef63f3800c8f6b1fac00647b180a223b23d7c0571cc11eb62068e9a8f531e8c72147478f3e3842392c0631c0d1c460328de48dbb193c704413f831a04fa35ac7a30db91a063d087bc8c031e843e041a78312069a29fc7a50d0114ce3cf87b08a071e7c3d744638f3e1eb20dac18b0369108e3cf87b4828f018c0a342fd8bca108a040c65701010b6e0318ec681af017c35a40c1873e1d1a05ec7a1017902560338dca80df11ec1ed406b80de035c699809500a232ec08582db01ae34cc04a806f0182015c0a38051197601ac32e8ccb00f2004401b844f0ada14cc17e82770a050bf60fa817701cd0b6e06b8d33012a014465d806f0182015c08581b100f2004c0bd42d385b61c42131c80710e1035e06080d700de236468a806b041a098a165c1a9019d09b62fd86b684c7340c0918cca81af01bc060805701ae00cc099801b0cb60fbc2318e5702fe179c06e82f9094e345403780c100ae) (ReplayFast.packedGroup 6 0x343c6488661010e17f4065872704b20bac0fa4263810e00ac1314273810e098e2348262833b01ac067800d07f60164047819d088609cc68380f51a52014424d8574897b0e4c1dc449b805611a41d9c4bb112a224c6e18e210bb909ce028864107d222043f182731c4603d425d820d1cc2241a139c64107d2388446582730cc218641068d1084e73984431419d811e0f8402c800d089e00dc0ce80e900f10676067808f00a2016400683fb0766352c683819d022e327404382451aaa19540fc81fb04b2032c738888107ce3af428f8d59060e33d2122c0510f62096c139419d8766023c1f0800d089e06746a5891319ea0f8444588c9093619546a086c10489126e6ac851d124509166a58e99048a355c28988f719c106760ce808e8767023c1f0800d089e033c028805907f619041f488811ce2067432a83b3022e07e412c80cb010e32441068c92876700dc165c05900f106761f084a4819f023c1f08059116e1292050c65903f1023e02c800d07f601ac047854d086e243c6e48e61192e03bc6a4408f814212f40678d37011e34d2098c6610e4e1f9c468408f80b2398464b808700d6242400683fb094a0cbc69e87610c7e016432a8e3703f6096417582f919de013c4bf80cb101a201c3f388cb011d033e006813100ee01ac05084bd00b23984484865b11b207e412c876b00b2196c19781f91b820bd417b82eb11b20334006842d00d6398448483fb0596033c24c849b04de378400d818d0766146409b819c8a3301ac15785190aae161464e899f08d226ba1d9c06b0b122bac5cc8b591706267c234852114f506761ab859f076606740b185b50399155e28c892110ea21dc3f18ddb097612fc2348557191e328c64687510a42332a28ccd3119da14844e140cf84b201ac02c8e611212033c6948c9d00561c8a067c0591cc20cbc3b980cf0d7218646e988cd1196370c4708ed11022323c6518ca10a4218fc28c476b921e372464d8cf3010e20440278de910e11c8e64e84690ed50b2e48482cb1a0d12f605088c50142003425e8dc9117e345a25ec0590cb607e412c800d085a02841fd806b026203a403b81170e4634a464e8087005611a43b5849904de378400d85ed097612f444a804f1b8633d41e2813309da33823b5cd55097622544498dc311c20f1c2fd85f90d6d1c8e00683fb00d60b2c1068d11120e34ec64946b999da32540278816859733fc648881108d221d43f1876a846f09bc1ab4131814201640358e6112122492067c807101e232c47588e6819b39646f24007819e001c06640a180b2003409180a1076e172401b844f11b2370417b8de5046d0286050805902463c3c45b800d0262337c6e441b3827e006a098c059001a3454216865b03f2096468187790eda34746888cd9026218f435c880a8143016403580a101de06cc7308c9a836701ac05080ef00b222dc0d984a500d603bc02c82cb0aeb398464e42cb80b2370403580ef02463c3c45b827b001a0fec70286190596013c67b8cd70c7a3512165c61905d601640918f0f07f601ac7308e07191e323431e8a471b5a19820d9c05902463c3c13d800d07f61ebc7038c97193a323431e8e051c4e202a050c2cb0142013c0d98db11a6906ce050804f000e0b2c02c88b7001a0fec03581b319f233d467b86591a7e07e2050c27b001a01ac050890f1b9236f469a40a19312016400683fb00d6028469b8cf5085a34a47308759193a00cc50d8ce08143016445b84a50246016445b827b001a0fec035865b1c0a07e47308759006624844388875100e20143f180a11a7e3282165c059116e09ec00683fb00d61c8c2ba8007009e06cc2528cf519ee196c70281f904b2372c25d84691cc2323a0d9c12300b222dc00683fb00d61ebc64c8013006e00cc0bd844f035206cc32d81f9094e096422f80cd1012370c1658d29193a3826234891e8e4709ec02c83fb121e372469a8e090c3218fc32d81f90cc2096446588e10e4515d64c4871900b222dc00683fb094a10b46e082eb0eb200cc7218d2919ea355467085750c863c2a721c75900660164730865b03f20034216827b07f601ac31f8e050596389e30c8d429bcf23343304989824609ec02c800d07f601ac64c8037089e196c0fc8989121e36f46e4498980b2048c64c801302f606a412c80cf1012370c01980370f5e0b2c4c48d28859724846f3417d85f207d40be82590595388e683877519f938462c9859d0945383612d86b69c13341445b8d4e8a1b14341ef4e0780b222dc4378ca09c0b016432d800d085a0fec0358cff03f2379c077886f1929379e02c88b71a5a34fe12c8dcb1a7d37962f381b49b9718f444987e311c2233c35b85fb0cc1239e6e586191ba504c63a888e70262347a6e9c661041a18f431f8d1d065e357a6e5cd2d0c7a1adc2fd8661041a1d84688832f1a6137266e48d37089a34d26e4c4370872352a6dec05907f610dc682886f1a92326a6d8cd530dca33ca6d6c4b30c3223344658dc30116387c1e180050a9e05b26d3c7790ec233f41978d0e9a9320446a3c469121935164058d438ce219822abc9cb0aae270a69fc5ed097d34ee25d8905102134ce30e8087005608a4692c0a31b920f1a690c5eb039934663248edc99b710dc21c8cbd0ee632fa65dcdc300a2336c64a812f010e32ec3f04d159a6e1de46894d038eee)))) (q (q (ReplayFast.packedGroup 6 0x33ec66a810d1ad603d448940cf87f633ec28f83e119aa04346b5844b1b3603d4252864900b20f8425281f91e1e0964067423784da32b4018823684df00c403d426d810609bc66a8055012633ec6cf848908ae09b46ca44579b3e33ec1378cd500aa12241fd83e100a6147c2a385191b42190422b8ea107d514660498445089636446cd814d08d2251a22bc10d1ad608341018d831aba334c6d2876d08ad12261fd810d1ad603ec6cd84330912112c7878d951b22368467580530a3e00ac32089a105a112fe327862d03f607e40f5852d03d109be041810d1ad603b467d8d9f04de36542a38912878b18e40f5426f812609b621684331b22366c0a68e08832309f448c410d84de10946d18059021a33540c88d9500a21ec443f88811b8639c41e28cad010e09b46cd80ef019609646ff8da11022364401b875884db049c1368d9f0892020a136c059024e12246c8826d19d60f146568027021a33542128da3032236543d8887f1b8613b416883c91b42184c247c64f089619aa244c037087e01f21e2c10d19aa10946d181911b2a1ec443f8dc300b209b46758031023201f41e2844b089210fc6d08d9f101636421e2c10d084a064425242ff8c7207a20c8c05903220bfc093843301050bfe1368ceb021a33546cd80ef0246020c2168437087236446cf8da11a8e202a169c23f03d10abe0b1851f052f1f944414277825e021c013829702c509ce093808284df0fec6fd426d80661d62086c26d1b0604341338f1084db09b46ae8055021a00d403c426d840e035c6d0426580aa01ea11bc05500f108760828078832321bc656417d806a17220a6c4890b0e123a066c65b01b607e2006c2770caa07f2003c2771169000e035800d0006001c0be8cb900b2196c10e80cd196210b465b8439197e10dc65e80e907f601e400e8031006624846578877025e13b440c814d19b606446648a46843b10e465f843711b2331c2168cb70c32016465e80e907f601e4372803100663314490819d8c7e350a0bec00701d2000c02c800d07f601ac03c8013003a00dc0188033196e322c657846901f632cc45b8cc10c8a05f465f844d197a13b41e288711c420f940b1851d118e32c20bec6450c3220444388dc31c4223341f4866100a632c40a3817f198a0be43b18cb482c7014c4c9400b8cb2002a047c6f10c21002e1838264800f000c0478cb9001632c40038cbd0267147c4e14007800600342218cb7089a32fc03583fb000d002e001808f19722c6458b8059001a0fec03581471cc233146458647001632f428e81630c9e111416d81f903f632dc65a82eb07360bfc0158765124601dc0b98cc30a7632bc09982d3046d05ce3668e9f0e4e1f9c43b41638006023c035800d0016016422780370eb232cc2528cbf0caa07ec17c820d1969002e1fd844d0886002a047c003001a0fec0358439085a002e65f8cb7000f01647308d491915000e02c800d07f601ac001844d0872193c22281f904b2398400380e901de24247878079192e325464d8e07191a007432287b109da21fc4408dc311ca09b41e4400780060164730864f03f209640068445087211341fd806b02c60144003808f0016326c0438469005622ba005c0590c9e07e412c8e61011e01440fd82eb02e625dc64783e71102220c7388e690196002c0b6417380a2021c01580cb11da39c428f888107cd023e028808f0d7205cc1f3400782c60144035800300b2398432781f904b20034222844d07f60b6c0a380071936354c04386471b7d001e028817d033a395c0d48007124e39c401588811d7a328a0cec051033a324c64687770bda22a20cec051010e00ac06582731ce213b44408ebd19c505f60288c951d9634c2099c059006604cc3ac8279043a006a0b1c003001a111421c8d2300b2398464b806b08d2021c32781f904b20fec2528ebb04de34046998d391a32058c677804f0196201c44984ba82c71d4402c8e610872325c2228d23170e2e1432e8dc90c9e07e40fd839b089a0fec03582db028e0bfc1ab816300ee05f4169879282fb00ac2348cdd09da17b4455416380d6348c7308c9708d2222c4cf891e819f01441f38881119239c44d382ae811f349c28f8cec8007016400683fb00d6023c1f08051033a0cbc73080031ab2327432380ef010e0fa44408e710196096471b84a48007067402c8e61065e023c028806b001a0fec32083e91c42232c00180e901de01e46518037192a18643ad8660800701ac0478051001a0fec32083e91c42232c44088e50fc639c443f8dc3033a016473083e102fa14642218985097e17ac067886302c619843a8857709d2155c71b82590d72032c00183c88aaf014432083e910fe370c2ab8c9519420f2400182448aaf014432083e910fe370c0438811048a34b20b1c64100b239842fd86170c3238346978b83170232ec6968275006614240b1451980d601441fd864107d222043f18e7100b2398419783e1089e00dc2e484bb08ca14642ab85dd010e0914065857504b238da2eecc9b0ec2328a2bacd5f0ec2353a2abc03700a219041f48e211196220c3f3888111ca39c419780590cc217ec2fe86131c1a0f7c27485570caa38dc0fd825905d6032c0438ca312ee1c9a2abc05107d2220c6ed8d5f1a9e14742ae451980a219041f48e211196220c3f388811ce201646828da7117a) (q (ReplayFast.packedGroup 6 0x357467583d98c5a0ec616a81ea863b100c1f44243887a19aa0b6c2a9061105ae08a829a821b19342158e7881e718ac6c8406d9b4601d46448c51189e01b4007801d021a36840b6816b195a00f401d80391b2235746758201040a18946b58d830c9e035c7608cd50762090c024831d1b3603cc03983b30fee36546e183c91d2e13c46cf8da5086a39ea18ec121053d05b6007801300220c740b68d90863b01d4644862b1be60c746ae82051b0505b61fd866f00ea322420184191b2a367c326878d0cd6360c31682051ab905ae0868da1003a003c03a8c8902d635ac105820101ee360c6ae864f05b6010c01f862d03f633ec6c88ceb05d6012c09780730fea1fe404587e302da146c1ec8d9b1bee365428f8d9f0f1a111c33643d980ea322407b8469097505ae0868da1003a003c0b5432d8f1a111c337423d8c9a1e3424e416b80ea322406b8dff19aa0964024808701d601cc6f487f4821b0074007801100ea322431e8211041e08246c18d6b1aba010c01f803b1b2233ac656841b021a3654026816b19f60be40fa825904ce335404380eb0a6105ae03a8c89009a04bc194832d1b363354133811503ea039c175816a821b186403a8c89083608246ae820f1ad608446c18c51189e113c32d8cd51d820124075823d059e01cc0f387f70c6e370c4568da480db368c03a8c8918a2313c0868cad07b201b46ae84bf1b420844107840f1b0635ac28c8d94897f01b46ae841d87f61b7218ec3fb083a0c746cf441d87f601d4644840d1dea3652036c075191201b403883fb195a31446278209040208146d08d6b1b06193c06b82db19aa33ec043841d1b2a019c6e08ec103f237d4175833d04b2146c2ef80cb101a12fc734878d02da151409685951bc512fe03a8c891dee380c6c884151b35107603a8c890812100c2068d9b1b22367c3c68e6287b301d4644801f18a2313c20e8d9507b2335402480eb00e61fd440384bf1b42084410782091b0635ac6ae851980ce196c760823d059e079225fc075191203ac043804900ce05bc6ff4457886219aa1ecc44f07b23682227c06100ea32241078d6b04ce206a20ec07519123144627832d19aa0f646d08211041e08246c18d6b1aba017c13381f503f20bd417b8605080b07ac0f482cf046b08d41ab43d987b2035c6b543d980ea32246288c4f0402357402f84be865b007c07583b286531914026801f01f207be11b83e8821b368c03a8c8918a2313c0868d5d0412080410280231b4235ac6c180d705b6193c66a8cfb065a088c1218ec100ce365420287b110fe220c6e1883d1bb60ecc07480f31b360edc14e81ef07b219a41948613056e07721ecc4050ea21e343c48d9f1b4a147c74f855d1b2213a423d843d07b1101603a8c8907f610242018456876701241d9432d80ea32240868d5d040235ac1048da1040a360c19683b1023a0a7a196c64f18a2313c76080d700ce12940908712821b08ec0868d82847701d4644820b042235ac6d0823f04e904366d1807519123144627810d083a35ac10784051b42366c31684bf05b6193c0f581e900ce017c164823b19aa0d5c07882f703ee11c41d08d9519f601d4644832d0f1a367c2a388850992245a20ec10d047e07a472f86050c0e0b247608ddf002a07dc11082f706ad101603a8c8918a2313c07e820f1b4218b425f81eb008e019c02f82d51b2a3354675840900420ece3d882379c6201ca086c2cf046d01d603a80591cc101d603a810d1b360c162248251824a020a086c075021a00dc22181a2821b04346b58cad01f6094467d8d91005611a418283b319aa021c027805904a233ec656810d1ad628dc03f8ceb006a04bc6ae82250f82200405143b38216020a182c07507f610dc6ca8053076509466568075021a35ac1828d9104a20fec224844d1b363684131c0fb1a9109460868d6b1cfe00d428c8d5c819f18dc0f54075821a35ac2278da100ea08346c1407580ea10142168d911b3e09446ae803518a2033c6278dc100b6196c0fc852d03d218dc6d284eb089e36843b682d5064214544de42498b061512067c075080a10b46c88d9f04a2357401a81eb0c6e3694275844f1b4218140f2810d1ad610cc6cd80cf083a016c0748c51189e08346c188d91b8207e40668cfb05ea0bdc12c821919aa013c1ab824904c632b2227c07500b609446ae8035087201fa20ec07500b609446ae8091806a024203ac075080b09446ae8035034509d631681e880eb033c29d8d9504ea033c03a82511aba00d46288c4f095a12fc2274275819e0fec1288d5d006a03a40868d6b18a2313c31c844503d607a46d08373080a335408b8cad041a021c6c1824504ea368a202c10b019d09b626d8f0884a3033c08b85570aea07546cf810d1ad632b41288225080a04346b58575088a09b2202cd9b12da10742028da11b2a18ac45985490b7a15922bacd91005e189406780e91b3e04346b5810b024a045c66a8d9b195a10441128469010e34922abc125019d14ee0928d9a819f033c0868d6b0a32357401a8c988a33080c0ff8da105b6360a136c2031b41033e0678d9500b609b46568489806201e211bc24903c9033e11b826d195a00c46cf83e10a8e033c04144579b363644315806e819f0fec67d851f19aa013c0678da10c820fac43f8dc300b2115c6cd843f1b22202c7878cea88af) (ReplayFast.packedGroup 6 0x25fc1078497164525fe107897f17d6010c4cfc201171d25fe07b840310e525de249820f180524ce2ce858b09161a3c114833f06a2094c4fe846b041e305a347c2010d1d24662328e0b0c920cfc2c983471cc61e243bd8e170772180450389f10f962822347c20b021a192407b8229067e0d44129818d031e001c0fd868f1be618b42ee86690dba0c841fd8b1d178221ce2368d328d1f001c034833f06a2094c2c9859916fe0b6c4238b57172e1a3c1968b8d0a8a1ade29089728d1f0cfc1a882530b3a162c245812b00d611ac4974329869a166442386b6821b0cfc1a882530b3a164c2c5834d0b3221cc3478201041e082c48c810d172630f41948bd692330d342cc8ae916062bbc194c62d0c9e211c499410d8b16167448385930b3221cc1a8834712321a3c100820f041604342468279003a0cfc12980f7065225dc236897e92ef08a406d892e86530ca45f5861d147611b420188d791ba37ac1e343298c8a08a433a864f06522dfc5e0862d0c3a28ec30888d70d961f72194c64f069a166416d8847065218b4499c6110d6f23c435a43298b260f842cc854b17022d5c5cb846d0a4627e2086c34d0b32010c5748b8f16fe193c31588470c221ad473c810d07f610f45c2832900d51a3e2c585930b3a16644398907069a1a3c35b83bb1312080c0ff8acd1572193c31588470c221ad473c810d087a128235bc68f154608a419f835104a6241c1a3891904f225dc33a82590b3a162c2468abd147611b446b88e101b624bc77389928d1f0d441a3891904f2042c4838035044e162c2ce8037091a0cfc1a8825312ee06242c985990d1e2624579820303fe2fac5e0832f05b60ba45fd8b6317ce151429089d513f20264499468f86a20d1c48c8907006a089c2c5859d006e1234019867504b2007419f82530b2616643478ae9147611b446b892f11c203ec35b806b0c8a37442bd468f867e162c1a68599040607fc347846d121e2c0c5718aef0896193c73c82e9161a144c17388df89e20afc4f7468f8c3a19d40c489d30d1e235c46e88df11c237ac3f686b70796077431d8643029607ec59b82fb16a525de2ce858b16162b54114803712ed264e1a8834715462b0407d8dd1158926264c48043006e2aca4c4cabd006a2e024c2c2f91cd925fe5ef8495121d246648c897f130a2acc10781f90c9e2e3a4c2c97f0402080c0fc864f159925fe48c897f15d2080c6ff8b029213063c0c5890892ff162c2ce8907006e123419f835104a62464113803712fe24845c0497f806e080c4b7846d1bfe2faa4bbc48d12422fca4b6c46d124f08a44b749198b1616740c7818d1be612344838035067e0d441298919154607e4327820f160524661148919124311b44fe4919957a07e4327820f17d5245e29a83089227080456842279226089c5834913844a08a45c8490f921e11ac2338af2921f2bec2368be29213043c0734907831a063c00d48f784062c0a113c22715d11c262df83770e110a5e28e82971d7923c616b81e691db02740cc415782ae1c0c28a46f982e205d400d43338df21c1c30842338b5223aa117c233066608ba042c5df010a12aa475c367012e0662473c45f091923466c48c810806364a463c5c10dfa23161be8532907b171c41e48bd86b609f445e48bf8e6a178430042fd8e6a0bf245ec217046122d62ed83a31bb122ce2dc8dc4915f1b8c16148ad87ee1c5a455c3711b8922a602f81f4914718cc0f448938c1a3a9a437c6d709cd21b62f28e1490c718cc0f34855906e2152430c6370c66108a41ec37d1b891f7e37f85328f7b1ef43ef482d8b720dec2ed839f1b8a18046ec86970ed5205e31883dc901f0dec2dc8532901b218441947fb8caa07da3fcc05f04f11dae3288dfc8e5320b44514723849a18cc0f5471389b6150a372c3f50c211ae602f801a8d5b0d1412744fd89fa167a0f2c03f03c919c604e86890c0f316c64f8205194d177631681e68203026c061827f035e040440a88348b930e6c356457789da00b46ee45758c5a00d40f4453b887223c2006c05f0019113e2ed860080eb18e421d806e80db01d4036800780be001a010c02108323a5a202c63703cd0bde31c804303d108ee01d81e882cf18e429d40c9876e17d409481d080eb01d46448cd5009201b40648d6b01e2059c6d084051b06113c16d82f719f636942ba8ceb0402357431686dd1c4a0fec3a8878d00e6367c3fb87fb09de370c6ed855d1d3e147c11d457582ce36842028d83019235ac03a8c8907b208046ae43d9807e0f62202c075191203241058d6a85ef18a43c48e2485eb1794300423b9b2210ac6ca422180721ca20b3c075191203241078d6a826718e402183de8193032466a40f38cfe0882064c06d04d219540fb857500da09a432a81f900c6019c00781f700ea32246288c4f0192368410882091b06357417b82f5080903266ca8cfb00ea3224024806d01e638940998d83040a357411d8cad003e021c07580730fee1fd4710880707ce059c064413399f636543c68d9f0a8e04ca2bac6070d9217942ab40f380ea32241fd840301e619aa2abc39f0c0105ae133816a8a9300fc16e80ce8a77010c1ee452f8ce20f1a248c4910a5314bc294859e8a630edc0e9452d85aa056228cc62b087a01ba25fc04110d901be01e806e893b1f8c3fc444f80ea322400e80230042))) (q (q (ReplayFast.packedGroup 6 0x6340c7820904222dec5cd8df31076196c5cf81f90836237c5d3881101f238d246fc351068e3742400c90700ee2ebc01086310c6618bc400483f8312062c07480f912fe2e9a41dc04d00962e8c46c8b5a90032dec5cf8bb9067e162c1a6859904122ad40198b330a2e0b9c27882bf13051f0e0c6818902b51f061088ab48d6f08245bd468f8c6210ec1edc47907b501de0c6818f00ee006a1e5c4eb052d08ae26381ce8257111c335409f8dfa14ca03bc021003a027c03b812b0456193c1e54677846e1eb21e5cab5173e2eac20c86270312062c335866908622e8c02683cb00e603a424dc4c703950f2e20c87f70fea370c7108ecd0f5a2ee43bd8bbc85d31304335422b813e2e7c0958aed174e246c2348ba71756164c2c585f70bda29fa095c077156a027c5cf8aed004204ac5d380f9082a08ac21a8ba3009a126a115c02102563b3c2ce85930c921934250412b8c4e111c1134077813e0084313803300ee2eac226866b0cde19240954077973e00d40198b33067e0d441268aed0312162c2cc854d09da14441158ba7123611a4208896f13be295c04b8077128908ae2a686270b261664225866b0c9a192c5d18bbd0a820ffc28e8a5c844f193c335412b976e2ccc5cf833f0b260d1c2c5834d0b321e1c3c0878d1772145c6ec8bbd17360b8c27887b9057a28aa04fc0210c4e010c01b804116f62ad404f8b32821b063c0c580e901d6039c58d409f8b2616641028b9b108e0b6c32781fb177a2d6c175804b013e2eac2a285210eba39a444187ad174610ac6fa409f88821e34336402186a20cfc1298907013e2ecc5768021173e010c01b8b7b156a04341048205175e2e6c31584410f1a193c336410d806e2ad45d5804316f608ac2c98599041208145d78b9b108e0b6c5de85450d6e2d6a010c09f15da2ecc483801d067e0d44129859d0312162c2cc83bb0c3a11b4246810d04562dec01a803f156a2ccc0958bab0a22106401084ed10f6277c3ff809700e6089c4a2412b806a2ad400e812b05d2106c2ee8bae825700d455a803f067e0d340f183cb0836100c5d78ba30c9a08f409582e2879700d455a801d05d30f1c43d87ff0312257c04b8073123e089e02680491746033458d412b87f6106473d8baa821b162c2ce83bb091a027c5768bb3067e0d441298920813f241c19f835104a616742c5809f160e04342468bef02562b4401a822717220f2c174807709b2306c22582031871136607d8469125d0ba660384d9164e0ba460d846907fa27ca174c189021e0ba449689d1013227ca174c3ff080230b41748c3889b3301c076845d09b20ffc30fc9a718591366092892c88bb02fc70843cb813e0cfc1a88253120e04345f7812b15a200d4113858b0b3a123458383cb0926117460d43cb813e241c0958ad1006a0f2c5c8445d88d225ba1e5c351068e080c61c864f03f210e443282788307269c60d412b813e0cfc1a882530256083c61c412b84022e44316820b03ce2f4c327893303f50436021803712262e4204fc907067e0d44129859d0b16043434788df045204ac0c18037091a027c03b896d13120f2c5f1890f01f624ba1e5c44b04062faa04fc58b006e167424688df045224842cc858b006e00cc2888229003a262459d89a10c3e08a42498bdf04062fac04f81dd03fe0afc5e0866f0f122fda04fc83b107e20140928497163e021c0768051013e24c40a287c0830704ac19f835104a6241c086868f11be08a40c183cb09b211b44c48abd00821174232858b0b32382c48c851289b31a3c0868907067e0d4412988df0256060c1e5849315822b24114801d09b2262455e80411556275441f880513f2028e04380ed014513662ce858b07760ffc24689f28797241c086868f067e0d4412988df0256060c2ce858b09b20eec236848d079513664c48abd087a11721e5c907021a1a3c19f835104a6249c46f4183959208a419f835104a616742c9858b09162b1423585f70bda27ea095c33f06a2094c483810d0d1e237c114801d0b3a162c4de818309162b1423580fb125e04ac1e58989157a187c0208aab09b227cc24f89d5158220fc20388db159a1a4c70585050f4e2b6226cc44108bb080c56643cb845211ac07d861d07960fec4bb43cb93e6127c1fe8ac083071a3c19f835104a6241c08689bd1542153446f8229003a16740c181890b16062c256897107761874236848d13a6278c2fa849713f62a9c2e785a90bde021c07688b901462004402849310ea2b041e58a070f8213643e1867708b925c619f835104a6241c086868f137a237c114801d13122af40ea804108762aac4ea84931582281c24b8aa7010e03b44b84a0780a227e624b8aa693df07fc1018ab9065a2b324eac61f045207740ff8203057e2ae432a8acd1cf22b624b8caab067e0d3441d883f0f82201404f8145028625c44b5850505cd26f646f859d0b1600dc24689bd134f06240c589a6937b00dc11489a0934f04944bfc5f50395237e2ce858b154600dc01a8033091a089c57482031606237c4bf89a1921e25ba4bfc64915c62bcc2c585990896124c57b8e7b15fe14441ff884291bf2b8c5748af3067e162c1a68599161a0b9c28b88de92ef24341e3468f8d1e04341078b030c922c0c19f835104a608041058ae915de07ec31681e712670c84334468f821a241c347893312ee) (ReplayFast.packedGroup 6 0x896010859d0b16033424e84870256084c03b843906a2063419f818f17d611a400d8035049a2e3c112896e8427001c2ce8593042510e609580210b3a164c00384391606084e10984a2887301dc066818d031e13641018ae8825710e40668077031a063c0958c17003600d4400c20300d504ae066818d031e04ac26cc035003504ae03b80cd087204ac2ce858b093a121c1a8833f068e093448c881b04f2219419480db09b10ca65f58203170104ae0958801093a0ca447b8413160608945c748f7893a0ca40c6818f0036007443280fb044a11a45c7890d1c3d219647b8ae88873167406683510b260d1c32781f904f210e4250480195f60894035432986522bca21cc43910c912760c6818f006e006a22bc941125202744964329844a2e02095c035120d033609580cd0b3a164c2508245800e128a0bcc20b178903360bc8077031a063c0668acd065201dc0bc812b019a305c56682451606063c0c6801b003a2fac20a846908ae12745b5445791b2126a066c12b00420334109c6270cf238e432d859d0b160d342cc8dc11dfa346439884870d6a1bc435140cd8042189c0c7818d003600741f0812b00ee16741a88593068e162c2cc8ef9090e084c46c881b047a211c13c87c50a8a37d40668457048a246c60f8c1316ce2004612491b8b2616642a283470f8a246c5f98be717f620045b1491b8b2616642a2891b1c122bfa48dc3fb068e164c3e2891b16222ddc234849d809612ec24e8072923725242348b0b15ce200629087b9129d115e2c985990a8a16742c5848715462b1455e8aaf13262b2456e84690a42251a109c12b0b261674253818b067e06241a3858b1036370406d82130bee0ee40e74213868e0d34700821306110b66313834d0b3219e468c86110f121e0c35a422b8de214ca095c22b06a204ac1a382d8845705e41158acd00ee2c0c095818d031e0ca461e8c030c8a2b3407b801f17d6100c22b452d831a062401f852c8937082c5e74457809a07ba194cdf3133d08ae115812b0b3a164c194864d09550ca6115812b0042189c22b832885d3189c19f858b0cd619bc30587870a661a8a115c33f06a208ac12681890316044c24d86dc845708ac17481890316130c0e543298b3a164c25542e9898a08ae010833f0b161aa429980210c4e1a9c305833f03120d1c0c582e90652177408983b904551f06100820b16fd17763c4866887a3063c0c584c901cd0ca601086270d4e182c0958351068e09e40fc42e98042189c353860b0cd5098e19f834d0bba241c01f82e28257008409582630c4e0ba476f40238046007c5744263804204ac0bc8077159a19e4100820b171e2f3c32a863306521842095c02102f201dc1a8833f049a18cc131812b07a22c0c32a84931806013407b87c11886191c00381f9164609640438dbe8f83082c4238bce87a319240108679067e0d4412686330b160f4436e84c10d46023c29943d18c9218cc33442e98c920ba2095c179004219e419f8351049a18cc131818f031a37cc55e8acd0c92124c0958ac90036184401f8aab0cd213b43a88ac9158207ec0038731154e2b74028829682571924319812a84c7063c0c68df307f6124c13188671599098e1fd82630806219c601426387f6219c5f5417980420d440c6833f031e05e440087c107a237cc126826287a3124c489841b081e0f42489cac108022af23e0c17900ee06340c7891b1be61f043f2480182f206340c78801122637cc48dc91b0836107c5f1491b958a104c55e491380ee083c3f2480180ee083c40087e500ed20060bc8351031a0d1c0c78df30f822af42008ac105b3125413c881a82f301dc107817884c718c416c424581fa03dc57d4179848a244c03b8801157a05e45648aa31236098c562491b885e125456a8351068e2a9c13c825b141d091603b891315aa05e45648aa31582091455389190312062c089897e923316742c984a0848b021c076824492272a8c4008abd00ee098c56284931582164c2cc820d1572195400388470e4a2a9c56e8aaf0a9603b4291894d09922992400c077031a063c400417980ee06340c781790f822af4400cdf30fcb080c55947c1841e01da1e8c49317bd0b6623c8ede82f301dc3b9820f02f106760c68189007e056a0bcc20d0c322a8c55c802b04062acc0bc880b1d3e2aac2a48ad882f3211c0ce8adc821b19e471c407780ee2ebc0868b9b0f8201dc5d7810d1736241c01a820716f504360c6818b021a0be40bc410d821a241a11bc18d0312162c2cc815b05b20562086c23700ee2bb45ad8baf021a00dc019832f10022e7c5998bbd10ee105c27687610a421f92086c3d117462ebc5ad854d06a2164c1a38599156a244c4238bbd0a8a148444684590992374408689229227010c35b43d1803a2d6c2a68baf0312164c2cc83e10c82102c28f816300a6150c43f88871b861ffc4008ab5110a2584039845507a2243e04c89ac900300dc0198b9f10162cca11bc077175e2bb40c58bab120e20045d18641046e2ad401b8035173e2dec2008207134e2e6c5d3832f102226145de887116b638840298e80846f08442078b9b108e2ef4026801d031620fc4c28b5b046e3a0a400c907003a01dc5d78aed1002243c55a48019002241c5d580210b3a0d4419f85930b1600dc01a8437049a196c0fc886511be129c2438ede921f)) (q (ReplayFast.packedGroup 6 0x62441f8211040a30e436e8b9084ab062c094818912fd060e0ef800f03062b4420186ca8307077c02d8c0707fe30b403d818283bf01ec60d82bf187220045f781df0836105c30f8ad083bf127458382bf1872008421c880117de241c3e18b27010e1864015858b0b3a12341a8833f0312219456880eb08ae24a412a803f03be2d2449d814b02860f24024890a90cb241c4008bef0b16167424e848d160e01ec60d8351067e06242cc89a7006600d461685111692095427689db14ae02744fa47c3831e062c3e14801831e063400d818f031a37cc5c882bf187200dc1048ad0887310e424ec07b1836047c15f8c3910021274365c885180d127615f8c3900f6306c0c4818f0d962004059823f1722082424e4801806200ec5688209172111ee01e847b1c891b2e15f8c3900f6306c336847b17de100403d8c1b0cda11ec5f78465057e30e4365826f15a11b2e30c8641004a14641e3466d86a20cfc0c4818f016a02e401d824e8a33013443885099c420c7221cc02100f604a460d42bf80f6306c21c82bf093b09ac56842bf80f6306c21c851917de0d4419f83470b160d342cc864f03f212746e88885024200ec01c866b17222d243148c4b05ce145c15f84f1143e01c449e449d8c9e07ec21c842d176608041058b9117a600ec31681eb064219b221cc439180e01ec60d8495164e2c1c24e8ad101d619346fb80210b3a0d4419f858b1dfa19bc335848d17de18b412a812900f6306c0c484d308ae15ac20c8c2c893b09cc010443980420f84216c59d0b26035c75d84aa84d7046c137407b8b3a164c256826b09461b2c21c8b07093a12b41a8833f00f6093c08b850880f7200421c8b07007a1b2c216805b023201ea365cad10d962192442c18d031e019c00d48019002219613585930b3a12b42514801893a12b42c5859d090a10e4583880110ca1b2c568486586a20cfc0c4818f0062046412780ba8d9709ac24e8b91095a16742c982011766019c3654801895a162c2ce848504d6127421c8b0706a20cfc2c985091c8a093c00786cb916e129a135c439160e063c0c586cb176604244008439160e1b2c5d98109095a017c135483f9d162f4a135c59d0b26063c0c580e704d61282400c0610f87099c07346cb893a10e458384ad06a20cfc13d824f020e14262ce81890b16063c05c80b3007a121224ec4ad0b3a164c24e845d80be117226cc02507b20b5c5a48c4b1c6a23d224ec439160e00ec4834439895a024c21c8b2700be0f6c010448f841230e21edc26700be22dc1ed4439817e12b42ce80930b2610e403b845d80ce128a21cc0bf095a16742c984a7017e12b42ce859304d209d425143ed87f601ca1f3c5d5035d0f6e2ce859304ea1282196c59d0b26020c21b84a086532ebc2078ba285ff106c2108be684eb019c40d42258312062c0e441f380b6128a014c0770052089207bc7830cd1033632482d8805301dc0148067158100a655a80cd159200a455989ef03e500a61f080bf0b3a164c2518ab50052096c56a82590ff609d456682eb0caa01dc0318aaf019a2b241f08aa300ba03dc55e891310e62b4433c86330d9238e43db86cb0e821cac56e427580ee018c0078351067e09d4114825281ef2ad403b800f06a20cfc347825305fe27bc559402980ee017455180cd159207cc1948063155e021c023800f031a0cfc0c4834d09921314065880900521f840978aab0f863acc0ac850901ee2b3436e832d05c100a6014802b156637b455e41f387c2117207bc3e10c82244c6df40cd87c202fc2ce8593094601dc0318aaf0a3e15342c9859907c2150c5518ab506a20cfc066825904b62b5407b8077156a195433c86c900c62abc28f8047069a16643fd82eb03e60f9c4418e690eba2aac1148acd04062acc31985491c721d0435a42298cf219541a3834d0c4e0b6468c8e390e620c220f9c3fb08160f6a066c07700c62abc28f854d0b2616641f085431546021c02e8047019a07cc11480cb1ce222041f683e70c820fec1edcecf159908a628f8aa3156a0d4419f80f784a62b441148972819b01dc0318aaf0a3e15342c9859907c2150c02e8939019a2b3420584c9141903360c4854d0b2616641f0807700c6150c557851f13ae017449c8aa306a20cfc26484c50dba2844126809d13d9017602e80cd01ee03b40788aa281ef01dc07b805f15c10ca60c4818b12fd03de066805d00ee03dc112c05f154d03e63c18ee0819b016403b405d80ee2bb402e8b1b01d6016455a405d80aa018402e8ab501f22e9c5ad8ba301d206242c985990316072c41f8bab0a86147c4428961099a243a03bc0fb0042033403b812b8c6200dc21f83da80ef03342478033006a089409580fb00ee06240c5820d04060ca45bf8b31108e2e5c21c89a7024a2e340e587610bd6291a21cc43911be206a247c0cd00f203ec09280cc8873080c194840117090896066849d02562fac1128b0300ee033407d8497164603b42c58599134e04947878c290a222d14276894a844b10e41a8834704f2089221cc0cd01f6043c0c4818b0396131c041422581f603342ce85931212206c255412b81f603340108627091d03ee010812b01f608941098c16844b03340c6818f09b203ec400807681f701dc1128021019a12740958213087203ec0c6818f003600d44328d49006a0ca2432c4130651) (ReplayFast.packedGroup 6 0x3e456e864f0bba2b64366859305b62abc12185990a8a03ec1fd811502c2019c0668ac115aa1ee439540f781f6015c08a82430b3203dc5578063028e399c0b0cebb085a16742c98df7094d03de32781150b3a164c07b82eb02dd03de313864f0cd2015c08a82430b3a164c07b816102df37040fb82690955058602b816f1566059455c86270c9e19a41218ac9031a0cfc0c483470b160d34184877b15b20b8429982bb02f605840208abd09d628a20bdc0fb048616742c9858b0b32143c215843d0a16084c25040f795722b240b2833f068e162c1a68599155603dc184877b15b2144c17184ef057a260a07bc1651592164c2cc8dc11582150c07b416f807e01ea0b5c04300f50076010801d0b3a164c08a825502d622dc09484a682d7007412a811500ce04a4708411587b6017c08a87c2803b015c00e816b02f6077a0b5cab903062b3200ec0570486075403d8241007e00ec007801d008622dc11b816b02de262455c8aab15aa2b345648619101618f43bc84171a8505be15f82d100920b746148b0317d6106404380eb00e60ecc3fa8c03100e05bc13a42dd80920bfc1088b3715de2f045e5880b01d638d211bc00f116e08da168cbd7042230f215fcb2304222c7212ac18903163a2a06bc189031e035a121c24304aa16742c9845c848722dc12a82378b2616741ed84a6844b23e41f141f3888e1e1c33741df979e08245bf417b842205ea0c1c20704222aca0bdcacd040a2e3a07dc64f1d9d035e12380b2811718cc12581e880af022c02b818d0312164c2c5818b0f5e01dc0bd81230106072c2b485f7028e03ea045c08b0066060a045c08b01ae060a0cecb3309da2e7a07bc51f1319035e06b800f006201dc09186270312164c2c5818b0c9e19ac22585f70395035e01880370b3a162c4d3844d090e0ba2045c0d70306003c0188077024600d401b801d084a06740f98b5f166e022c0ef8bca8117003c0188077084a2f5c31e803717820074168841710e238840458163178a206c6e080f704ce0bac28d8b1d009e1d720f9c00f006201dc2128123006a01a41038b571662262430c81df171a1de420b85770a36147c07b8b84833b0cfc1a682df16d62d145e78b8f160604bc15c819d03bf269c196419d97d618945a281890b1616642888c290afa13b43f4893d13b2210404b81dc83071d6402c8e6100ed03ee2c98599024e020c21984490a8103de212859d0b26206c44682670866129a06bc0f701ae00c40078225076e01da07bc0d7001e00c4091807681af035c0c4818b1d16048c06bc0d701ee035c03c811701f503de2ce859300aa07ca06bc125059501ee12088a28043062c03d8c1b03060fec0ef8bef00422e44017862501ae2b44224844b086630b461c8c070c82080c1038bb317a6049c07b8b6f02c621fc6e18e97169200cc11b40f7930a326206bc0d700422e4403d8c1b040204a45d940d780422e440c4818b040a2f4c1008e8b176500860ef8bef03060fec03d8c1b01ee003c00e803b006a00fc0108ad11692035c603842f086230b461c880b033a21ec3ff80730092206c1338b2681af03dc01a8ad103be2fbc0c1807b1836013406b8c2d088e30e432082430a121fd2121c183033a03dc01a8ad1009a00741f6419d81ee00d4568800f0076008458380e901d61f0c59340d781ee00d4568804d07c2003c01d8021160e00740ef818307f6153422a819d00e603ac06b8b26833b03dc0c1803507c2077c2a684550c5a2fbc01f8b4909da2b44026801d07f61fdc3fa8dc31c4223d43d68c4b189e067477040f781ee15240c183fb048630e403d8c1b088e30b42188c0708962b4402680f71692077c5f784ed033a16642c585110c5a0cfc0f582d717a609dc62786d11b8a1c3213bc765052d06763a8877b052e01b207bc07b1836060c1218c3908962b442188c0703be2fbc2238c2d0c5a0fec19f834d18963b344388e210f5a313c325819d03d603dc171419d830601ec60d844703be16642c5850f0339090e0ef818300f6306c2c5859904862b4422482770a1e067403d8c1b0306090c5688449185a077c5f78433180e190430c83fb031a063c5a4802d1d2e21c4710816316de015c00d4277830601ec60d824315a210cc6038449185a077c5f7861907f6334c5e9877904ee2d242bb851d0a3e313c0a38b6e84ef06340c482dd02b1090e36581df17de00940c183fb00f6306c107821117662f4c2968b490486311c6688c4b11ea21c471087b1164e017c13383d08487077c5f788b70caa09a403181f71d922dbc175806d025e3a520efc07b1836077c583811f08f5077e03d8c1b0306109c603843f15a2013421e8c390c8210ec61683fb031a063c0ef8b911be6090c5a4805f00c62c9c13b8b6e8487077c5c88639008601ec60d8183087e2b4421e8c39042207ac16a8bd283bf01ec60d8183087e2b4421e848e830701ec60d818304a22b420c1c18317de01ec60d81df187218ac327824283bf060c5f781df001e01ec60d81890b1616640c582090422083c5c88bd3176618e40f58ccd076e04a41ee82d5039e17d4289418383be011c0078183057e2ecc02f8059164e2b44078820f0402082c61c8b9117a618b426c81ea8873047c24642bf8306077c03d8c1b0b26166415f8ad100b6015c4d38c0716de30b42a18e84857f01ec60d818b0252))))) (q (q (q (ReplayFast.packedGroup 6 0x1cae63687a718d51b461a58de48d9f1b2c55d820d159d1b2e55b8b9d04222ec2363c45f095517062cd84aa846b192c3e2422186e608d411f82d504410fa62e083e8831f139c2cf40ff831e204c07f46bb8bca060c0b08dd88d731c643dd46b78ff63b0c6db46a180b207ea349c7370349115e2e08456810b018c0424691801e07d233bcec3012a07d4031854688e711cc54c45fb8d2617ec34846738f9e2a5a322c6ff0579087e10f85228c4b0d7407d415387de12920a7c4b1077a11ba002c153000a053a311c7a504360d5a30fc85104b913fe2ea84fe85eb1cdc17a400d874a17a400680bc8a1702c428545ed8fe220d21a5c0e10695038e1c681ae81bf038c06f45dd8d8e02f22cec0c3071a10c22c9c8bd0af7213441545578e1a0b8a29fc85110490d2e06e801a801b00346ea806303690cf61a5833d05c114b615686b4844b089416c452785c20b8c01f81e88a47118429f450d8556006a285c5c5034d11463a284508a130ab41ab44ff818606ba23fc37308fd13664658e210f610b266d583aa846b0dcc1648234893b00f41ef449b8dae1842247c05903e911fe127847b85920d5a239c7d5152d11762f483a50f89115e0aa81a688a31d0430843cb8d120f2a218c5d3035d0e761ce835685a700ec169442d82d210ae2e981ac87db165424243e986e6055405881a687c716cc47543db83e218421e8c7310e7618421e5c09b04610ece2ef84a682030e3408040bb884202ea196c419108508a622f822883bf172c0ef43298c7a285218ec04d063903b6076887285ff00b474b42e98f3a1b3a135c36704d508f62ec823c84131764104419d86ee06720c7c36b031d060e2f2818282f716dc0bd408b80b6022a16ec63711e10b6e20c8ecc85b300b447a400b8a72002a168c0531d0508de2f3823680ef18d403b42bf86e222ca15ec5c7118909b6033888c84d716c447642638b6236cc47642558bb6155a11ec45f0986129a07dc5b101f508de1d080e5036908a64b28486844316240d3421396022bfc2cf417782ee0ea2104c5b7098617da0f7c5270359077e2a78dae834b17a41d28600833b1bfc281408984f2022435c418f8b6606620c1c6c30e661a020bdc45f0986122a0bcc04109fe205a0b7c6a10e8d058635e8610822b17ac0e840fb8132066207cc7331e0103de1d288e881af11cc23f859e819b00e40d28ee3044102ee30c8ecd0eda350a045c43304d501de020850c80bb16f422f826c80af370c011404789821c5a014c593068e1802011c619078d007e23c8dec803b008400e80230052011c03d807700ce008c014804700f601dc02f801e808f011c35b8bae808f083c4cf401f805216742c9801f095500a6011805700522ad4566807b0fc9007e33c8023069a166432a80470e4a0174107820118062c8c5b58b8f009a03c4319807b00ee2c0c007801f010e38e40f582d505ae2d1435a812f1d92096406587e110110176011804706522e8c5d7883b041219045bd83e900f6221c02e8aed0ffe007c0394047808e08441078b9a808f126c5d740238b3a0cfc2c9858b0c4e008c03d80770116192c033805f008e19e468c8ecf0ef614cc35184c10945011e011807b00ae00a405d8047176e082c5eb404780ae008c03d8029017601dc03380cd083a011a066c1791745011e3228057004601ec01480bb019a007c03b804700ba07ba066caed04162bba05dc08b0c4e03e2045c08b004601ec03180768117193c011807b00ee003c31381eb01160334334832106a20d1c02f827903ed022e313802300f601dc00781eb06a20d1c1a6859906123b7402f81f704f219e430886f50d6901ee01d808a8047189c02b864f00462ad455981ff15720b6c334805703fe2ae455785930b321e343c487830a8a2b6456e8057159214842c9858b1d9e02ec03d8ac481770fec218843d15822af40298e83005e2112011c64f0b3a164c2c5859900462dec3e082db16ae012c77f87510f1a1e243c18545171a2e545cb85211d9e0fec05d8431087a15ec1e58b8081772e342c9858b00d601ee2fb85ed1521008e1028201173603340118351068e3b243fc8846804703345db82db16b6193c313834d0b322ef403d80230c861ee45d18bb90d6a148c36686230ea63994339861080f70d1c2c98023177a0b6c5ad864f0c4e0d442c5859907c2019c13a823d110a0b6403b8279175615146e8803d0072373c0ce85210bda17dc2878a868047193c31385dc803b008400e859d0b26045407d818f00f605bc011407b831e035c313864f0cd203dc38c80f90ef6058403d8241001e098a011c0d7031e302c02b824301f602ec618859d022a162c2c9859916560fec07b817b0046060a0c7c64f116e09a4031822903ed060e0248b0b18aa03ac33b417b8c4e193c33480fb07f604542ce85930b16166403d8241007e05ac00781e71d7607ec1908b2b1862302c62a8b4d17e62f5c02484ed04ed035e2c986af01f604542ce80d702df10c425340d7822a05ba05dc189031e091c06b812108a200f424180ba82df16742c986af0955035e0c4824701ae02e401e847d08a105865c98c55040a03e45eb40f78c4e015c1a68599022a03ec3278aa707f603dc07c82db0bba2b7455786b5009e05841758dc103ee2b0406682590c8e3a0c3088ad5110219cc3dc88e50d75058602b862701ee) (q (ReplayFast.packedGroup 6 0x181e3e48a8e80731e043bd87830cca18b4313862b029a08044c380390c0e27244c481d71a9a34ac6ad872b0f9213ac2698939151d181e0a681c50106037e0ae89251346258c4dd8071124100e631586270c5a19943c1877b0f02145401c85b5038a143c04187bf0b2a181c246897280731e04315877b0a2a0a6c313862d0cca26344e489350b7a239c28780390b1a137c26d80df0d8d24d6269893503ae1caa49ac9fd13ee24d425980711905263633280828403020c100498993ee27fc2ac86e31b391cae5c58d4c829b05344c486ad0402071c092872b130e1c2e1b6870b077126260a682950246070408e860712e726bc4ba809d12c51cae4e489af12ea268c0eb84af00d505364b9814c841726ec4e48559134505360a682018e56082c6b182011a35082e10582051a111cae6338c7103fe1caa0a6c125022e05324a6c4d11299261614a86ac90fb13ac43e496f92ee25bc4bf49838f4e35a24b7c20512dd25fe3d38d5092ef1e9c6bf40319a9a35f44bb81ff12de359c0418031024e05324bbcd4d040a35f2439c01710e51ab61b786ac92e704a408e814c92e3363c3d38d8c92df32143d38c86914f229c2f7494d8b6e3aa42fb49399b9a131414d491386e2140a24dc45f0bd2062c3cf8939017a069434d86950d86126a41ac271034a1a5441a47058d361c1421146738ad6072a02fc05f1bfd12964a684a4832b16c40ca45378fa219ca272c37b122500c608c803085670acc272421f8d82087a25fc351003a1a0c19f825282e71d5c0b9426386ce098a032c53700c90b7e17084bf05bd25b62c884a292d3141417140e38186038a4b2c5910b36129a4b0c5df0a85019603283f892bf005400780b2929f196c308494d87660fe224ec4830939136626c832892570ca4750831c8753051c1d48ec28e170d0c19c82e08d9f171c21146cb8d9e1b2a22bc5910b3612821bac37508ad01163188044873b062c1ce46cf8d9e082c1078bd08d5718cc355450186ce0a1c13142ab8b0624aa0c7c2ab069e0ab40c740ab8156006a073c5870b2a1c2c315850e8023004400780e689fb140427e494b8c620f5a24ec6310939251e02d8945806a01f24a0c82f035911ee01a8264859f0b3c23d493787f218342734191832224da286c50d06ad24de4a089eb051224da0c8c945032124ae2c384a090270e2417845579026155a0c8c191050e24aa4a2c285051625a24a0c283127d24f62c286b4927720fc76a842c85df0e3417749398b7e179470784631b8a1bdc19c86c31bb109c62df82709267060c2f289330d2a383a499c08f106a0ce4300481b8316206c0da49318c5e1a9a457c58b115e0072497c5bf0dee14ca496c6e111190bbe3f582ee9253171c6fe470f8c6e1c3a491c45f0982121240dc30306ad1b661be881a86070c0c36c49218dc6052c62f46b787321ada48dc019002e039a24dc49b0b3d246631b861092271a7437d850285e70e2c18782a305e51b6609c86d90569243e151890b87160bca285c3790a1524260d38549049913fe1c784fe90c7075c5014405880a218c28149079e1e00cc00b815e91f30dc4459c393116523de151888c91eb0dc404f48f18e5e13842a048ed8cae38a2442c5df110a0eca474ca991087210c501422b86f608aa164c30d059123961bd835691bf18cc351488d86c6223441f48a38126093236dc363107e36e445144e38db6138c15a42c185460b020d0c5830341139627286b4918b006400980b48f530d343d442c78dbe0b1a0b7c37b02dd230619583b891670c8c1dc409f8b7e027a446c14b111920d607c864d8b861932363c45f04d21b1c41a84a6915f1a0c45547b586e214ca326c69b0df6118a047c5c30e8e14cc34a869b011d0bd6326861084e31bf42314149873e0bd2046c2710119050e0a181490f691bce31681ea85630ac437987a89147052c457483f86c616b40a58196885b0e2c216480d874220fa1e2c04307890bce0b485d305e620340d6488d9b720b0a443c013002e01e2377c0c301fd1bae01d80ce8bfb1bbc2fe86ea910b12ac1f784d2910319ec2554873801e056a37ace1d0de92196171803f05c108ee0cd823a8a4f149c28148538baa0e440d64031806228621f3c39107cd1d060c5839b05f2099c3a08dde908b2b6c3d38ad290871a2453f4081894e1b1c26080808deb0b7c40981e88d4b18cc35243db8e021bd41ed48418f4a3b4a362c6c10d8a184241fc0e5046e018c23a47e986da1fa2284c7a30a1111d623a827888e70ddc3ef40f388e6293a046c08d01e5206e2e3881b10791dae2e187470d2a1daa41dc4e30b3d20d6260826c8dcb129c25284610dc908ee409823b05bd206e05e86790ed5204e16f863705c50e76154839c8a4f0b8431985268af70ee41cb81ca846315ec1184809807a396a403ce4f001e396a400c5bd09091fe63e0886c8fef15ec116425d906a214c12e45118b2e1624288452f88da14ba11ac64904691c7638e81ef89ae174c0f747c18d7a1f023facdc109551fc646d88ce8ed706943b580bc8fd30e541dc46ad8d5a0ee23f2c395051e0ee23f0c6ff057a072a3e2c6550d911f0e2f28dd90c021af422847c18d860cca3d7c3730e0e1a74281479d802a07d20cac09903291e261b580fa8ebb0dac460475989c21cbc37a852c8e8316440da473b8cb21e5a399c40118f9) (ReplayFast.packedGroup 6 0x1744e681f9029a01f401783ff08320344525815701161e9c6388e731ae503460a683bd06d6292203ec665134500be3c0877b0f06189c332862d0c5600c402e89cd03f205542a8802f00720b943e5807d1ae2039c06883a9032d055601c877b0f0618b4172862b0f02189c017807d1ae2039c0688a76819b1f2c4e7402f8f0218ac01c81570ef61e0c31682e502aa13a43138665006201744e681f902820adc30980cd1ae2347c3e5802f07fe10646ba8e7318e500be017835f13ba0f24537887b0e6e1d743f68a39104e07741c0886b050e0eaa066c0390ef61e0c31682e50cca01f44d140398f021dec3c186650c5a189c315803100ba27340668a1d057607643c0877b0c5600e428a8665019a2884018807d143900e60668031143a1e043bd87830cca18b4313862b00ba273451482c3007207e4275820480730c4c50b87370f9600e2161c665019a00c450e87810ef61e0c31686270c5601744e681d905770c4c50b87370f9628ca0ecc665019a28840188a1d0c56189c3c1877b0f02039c6b880d1144d03363c0877b0f06199431686270c5600c402e89cd0c261c641b280cd148a0c640fc81d914be1b8c6b884ed0f9629bc39b8a3907020a8c16188570fd60bc20ecc31903f21d4427482bb1ae2347c0ec87d710b60f2215dc7a705760c640fc87511a361f5c0ec887c819b00c40668301132d0aee10282bb0f4e34aa045c05f03f2039c6b88a4907fe10642de88011aea31cc045848c86031e043bd87830cca18b4313862b006201744e6831903f20c040738d7101a20ffc20c87cb1aea31cc54287350a750c063c0877b0c560c6428a807d8f021dec3c186270cca18b4315803100ba27340fc87a70fae1f2c6b7841107fe10646bc8d7318e2016c29d803300fa1cd42658a9a81a31e043bd87830c4e1994316862b006201744e681f907fe106418040cd81a21e043bd87830cca18b4313862b006201744e680cd14961b8c1b5830f146a1cf439b8a4d14aa15446a88d9d0f920ae44b78a4f19d225340198a1886d707e42ac8209149d03363c0877b0f06189c31580310cca18b402e89cd019a034418c81f907fe106418087a71ae631c43e5853b0e6a00e2180c7810ef61e0c332862d0c4e18ac018805d139a35d463987d70a761cd41048e12819b03345258319029b08146b840d18f021dec3c186650c5a189c315803100ba27340688a4b14ee0c6407381f9029a08163d38d6e83f325dc6be414d8f021dec3c186270c56039c332862d006201744e683ff08321e9c6b98c710f9614ec39a819681cf36046bf8d7108220ffc20c846d1af635d4639808b1951034637180cd077a292418c87cb1afe065c2a883a8819b1b8c4b88d710aa20c641878a4d0e7a28d202ec83d033a09c427285030c9a118c2dc805d149e292450e89f1148a292c1de81d70ab2349a02ec05d13ba288452f89f714b20c640a581d7013a33640668c9280bb017418c83131462285c39b80d080bb01741c0814d040a039c0fc85591451081668f8d1109d627844ff850114ed05366b68d17029a075c4ff83bd13f9053651483bd144d017602e8d6d1a2e053439b81970fa207e64318a30832f2a141de8a8e829b28fc1de8a3c80bb017451f85591481017639e826d00ba039c51685551461039e0eb88630ab227fa018c6270ef6244c01889cc80bb34441ff8d12806318ac313862d0cca1e0c3bd864b0f0200c402e84e901ce05340e3820b12ee25fc0ff805903f20a4c4c1414d8f021dec3c186650c5a189c315803100ba020c073c96f01ce268c2ac82091391039e4b7820501ce05344e48197077a26ba102c7a718f634bc1028d70832f296434489f70d5a09ec1478a0f128607140df820113ba279c04c86ee829b15642a787c90299039e4b7898501ce071c4218559032d039e4b784e9129a082a02ec0310c56189c31686650f061dec3c080e700ba26ec4c2891306d60c040e388e886030dac4c2896f0f920c043448a59150a15541d4c73514f50dae02f85bd08722002180c9f71412155439a8a00832f296434489f680bb25bc02e89ba829b29bc39a8a6480bb14540a08719029a08044d18925138615544e4805d095a07140df896312ce16cc1b581970ba620944158da912222054216859d131e25ec39b89cf07220f9c3d387bb017e31a463986af08e207fc104897302050806492815980e2268a0a6c73509b6143c2da89c90f92273a073c62b0c5a19943c1877b0f0226344dd8515006601fc00b803302460704385815881bf0a4c1dc405f8b2a161c28740318c56189c31686650f061dec0a68083006100e651986e3151d00c63c0877b0f06199431686270c5605341008031051e192c0fc805f002e003c1b78ec306020b8401c89c90752072c06f80b10b8a239a06fc4d30c0d00e60e281590a2a037c4c340318f021dec3c186650c5a189c315814d04021824325829b00720db417282e1026a0aa401881c5028e09a40fd8dc10afe003c3a7815b0bae1c4a02ec5b50a1e16342fb403180720db43bd87830c5a0b84154834f0f021994313862b029a080414d801d0c12192c4e4803101ce020c02e88010c0f1cac303405d89a624e402e874e8c0f01ac6bc8205190500c66e686070062134c3958d971b3213ac6c5472b8e56250c25789488e5712d42598a5880631f2453785590061))) (q (q (ReplayFast.packedGroup 6 0x1ee224812702ad01461b5803100a230ac61f807b04d22ec203dc03117da01ec61d80650f4a1e8c3cf8007164a028c5368e390f4e18dc62040a38f3e1e8422484c9098e2b3c078895712aa1f244a8407b80ca1e943cf807b0c660ffc35186a5160a2ec4232822300560b441e38875100a028c0038b2485a301943108c410a2a2f443af887916da0fa4365405186d601446198bf50c321d6c32380650cc2232c71082d116e60fa418e8ad680a31d6c3238065092e014441188d30816198430a840c80a301941688995009a01445908aa907d22c52206cb2917e2014430c8ea2881701943d2879f0f4201ec31986a31bae1304200ca6f14da1f2453342698f4a1e8413487c487f32b4c1ff8ab6825b186430a812c87d300d42248e7e876300fc1d843d98ea21d540f98c3487772f541088ad2834700d422481a286d71ee43d089ce86cb1d6c3a98c408603230c46641e38b2e1624287859107c21c642a08ba1175a078c5dd425189d62a22018c62d00623c1a100c51905b507ce3d1879f0a9214443864031806218b43d287a30cc618420eec46d0425044e5fe806d08da2c4a018c0310402044c0ee40318c5a00c4056c0ad09821b72018c1f300622b4a0f9c62d07c2166c2c8844b0aea219c054847b095507762c883e10c5a219c2e040a986a60d0405440318c5a0f842c885890b2e2afc30e81dd15b600c43378669088e192c2878acb0a822b7c0f1c4eb0eae147454440318c5a1e943d1803115be192c308403195b62afc31680650d9a078c556803f07b21bcc15b87190f421e4c42284470062219c3dc8ad683c71d4456d82d909e221dc71d88450dcd077655f862d00ca1e8c3cf854903e62ab42888acb0e1a1d443bd8adf0a3a15da056c7a50f3e1a8a048c59b0b12121c03d848480cb10740324087868216241a785970e06144c3c682e280cb02b4048806507f60d041a781dd159e301417b83c51bda059c206840907d20d9460c80870a0a141c171819b8bea04a429840ad80ca02440cd83fb1bda078c05682511586102c2fa8aca84a3103c21085f51801066e1b58ac308022afa056c0ad00ca02440f183fb06820d3c1288ac308161004565819b157d09460328091015a078c1fd8341069e106c207842117c230040cdc2f7078a059c04383e90a0a141c0e983b705c502b6032809103c60fec1a9834103360c0417b8ded015a007c094825283c738bc563840f17fd066e03280911c5e078c2078401157e066c56341e380ca02447178ac317fe106c5f0819b8252021a054c11b024e094a048c09100aa1644032859b09460fec128408780ea0bda032c3fb00ca39d4054406580ca0bd40cd808717d906ce2cd858902d601f4245419b80ca0fec210819b041e197c108808717d22e845e183ff0c36145413a8dc104da2fc45fe8bf904b209a4175851b0d9a2fd43938675112e23fa0cdc19b02ce1d6c2c885890f4a166c1aa863911da30dc282876718b1066e3a887a30f422fa40a1860717f9050e3a887630eaa2f0c26d8bf8825b2fc4065c3ff174102a60328abf010f18e438540658e16032c209841708360fec0278e75158d013e0338605092a18dc31986190776166c1a085890b2e0fe424980a9006a00fc01d81e315962b4c56d8aa915ae2ab428b81a7154a123403285350c7a19d4278846d010e2ac456f89df144a013c36681430c0502a630283f90926125431b86330c3201fc5658ad315b62aa456b80650a6a18f433a8ab115be013c3aa86cd083204b430284950c660fe403f8065069216440da86370f3e17d426980a90ce6211454e40a9869e165c0cd80a903651066554804f0cea047c096caa906a6166c5528de10056021c00d812d0f79032e17a80cb159e0fec73a42f58c5a0bd2065c419082a306461587490a2a3104310804b91b20d4c1a48275046e374424a8493009603a43ae404b987e1c2c3198c3b0cea186c6228643164a09d412c8b6d0096145462086cd0fb639c40658087160a047c3aec5f5076e07423a4c3fb0e26196c388471386920d3c6e0891704d91c3e0128cf08e171e943d1894e87cb14741f243078a720c1a377c05313291bae34288c28d5b059c2838968860f1e8c3d08659060e1d3a32bc7a30f4219643a4461b8f461e843c2860689b71e8c3cf84da8c0f195c29a87488b1b2fe43b68be88aab186420d8ed88a77303c3aa8c1080eb010c1a9834100e914563d1879f05ae1e2c38744db85ae1c3a03ac0750d1e094a17ac7a50f460bd2084c03b047e042472644398f4a166c1aa85910b122ff44768be0882325a40b3440388da0f1a1ffc7a50f3e0ffa178c653040a0bc21ffc2410d490ea62498ad686d7103c20d8be086cb30ac2078aca86030c045658c0108062fa2180c301157e10345f0430187fe106456142f189262f92177c7610ef22f72161c05512390aee3b18761179908163d287a30c7218420fcc61b09d6119c1e141dd980a2fb42018ace83b3186430b8bf8832f059c266813282af01644a241558a3a191c393414d870a0d6415183ab05de21a2073c3770b721f7a068c3990c01033622f8dee81170b5c375407d847e0bda02ec51f0ab900e6236802b11ae28ea018ca75033a288a017c7810ef61e0c332862d0c4e18ac018805d139a00bc4cb8313131e1cdc066402f80721e043bd87830cca18b4313862b0062) (ReplayFast.packedGroup 6 0x10dc56341f38f4a1e7c35541e382aa2f9430c846d0056370c46687a703b2186c613863f0cc1076636f8be50b121e7c2cb8c150a1e13ac53c405180162ffc17a8c1917ca019401d8e5f03d20adc31b8c2302aa014416a8163168101460058bff05ea3064048805083031a143ee41638c320b641128dc30bfe379a0aac7550ede1db46138bc90c363052028cbc90422083456380511751051e31b81e905ba00d45e4811984222b1a082c1050911043e2cd85910489028e3d2879f11bd002e05183e10016115a051c00700160f842cd896c80bb11ac07784ba80a308fc08c8180805700ac20140319cc22c22005c00b0a9a00c41f0805108aa028c5f68acf00ba1524288832d168d0176087803101462fb40288acf0016019462084eb05b621c443b8e211bb61eb402e8c45028e2db2087c0310146002c2a68751019e31043b8875717a2103462240a3801615341f087a30b221e842cb80a30ea21db43b080cf11123162067c63703e5028e3208051001601940518abf041e2e8413483ff17ea2fc419488cb1c421eb40b18bfd028e2d92051c0a30c8200c4005854d07c2014422a87a30f3e033c08786370a92044e16b85110e29043e018800b00a215341f084550c82028c067861900ca043c31983ff0762044c56d83e91559044e10780bb1775043e005854d0b2e1624287803100a20f8422a8065021e044c56d820f1775044e0898ad3041e2ed2087c00b0c8201440878c4d04022b4a087c051021d044e3cf84eb0f4e298a087c00b0a9a165c2c4850f00620f8422a80650f3e09a40878adb09d62114531410f8c820194087892b18a5043e32080ba819f1b2c55d83ff0776033c05d8bda819f1534032859b0b1218dc2a482d30a222ce424680cf15e1028e3208031001615341f0805108aa01942cd85890616084410687790d962afc1fc83ff014618dc2a482d30a222ab42468aa5019f13b42368a5681472afc185854d07c211542c485970a1e2b6c27582af14c22ac40a3879480a3002c2a6803100ca00d405186370a9207cc66981e90ea2043c0288619019e2ce41068b3507fe109411f8b4b169e2b94194802b0a5d01460328031001600d405185490c6e15340f98cd3021e19043a88bc300a208345d0842517ea0ca44658e2102c62d940a383e517f9033e0328031001600d405185490c6e15340f980cf056e043c40588711c4221dc40c857d00122652087c75117da2d1c276812519322db428f82af0bf215da065c51d1b7609da051c00b0a9a00c42c485970a1e028c5f68c41021e032c5b6410f89d615341f085910b2e059428f8543136d028e005854d0b2e1624287803500ca0d4c1a4864103b2028c5fc815502c62dd408780a3006a2f6c106811317750556032887f1046370c46982ff16a204b45ed820d0ef22eec1ff8425189a0ca4629412d87620b54168863301520792065c035024a3262051c00b0eda0764320854d0b2e1624287803100ca028c065816311061f9c09684eb09de2ff459e86cd02aa0bac17686a1178618141d8412d8a3e16441f0854d0b2e15043c78a88819716441f0800b0a9a165c2c4850f03b2028c2a0876d006a00c41a983490196043c5bc851d0f1e04b2087c05919320be4087812708ea123a096c79f152a2a2437184eb09de28bc16a8b3c8197002c2a685970b12143c0ec80a30eda00c43ca80cb041a04b40f140cb8b220f842a685970a822f740658bc283c7078c5df412d806a044e09382ca8197147412840a38c82002c032832f0cb2051c051816316c208345ae842504ae2dcc3d88b148147002c3b6864100ca3b6a028cbc317e20834065400b80ca0144089800b014604b45e68c370ede08441068acb175a19641ff842504ae30bc61984d9164104b6162812d0892002c051811300621e7c365876707fe0eec3d38a9c858b04b4224800b0146185c32086df022600c403287510f2219844658e21058a0c1c3778ab0858b028c032804d132904b62fa80650f3e1e8420040f18f3e2f543b382c48147002c089803118561e7c05183ff18761e9c4e6400b80a200c40058c41188a18dc3d187a506d5002e089800b0c3204b403dc20d1785002e089807b119a370c005806517d22f3461a86370a922d0c01683c701e208345d640f18b3616442c4859707fe03c203dc64100ca01ec61a863703e61d44330407b8226002e03d85490c6e1904089805100ca1e8c3cf81a317ba2f0c59c877d005a1c3427483c910e23884005865716c2146c02983ea8347084431b87a50f46068c56f836b8cb2184203dcbdb0422083456d807b1775044e028836b0a2a044c20b8c5882270dac0288419006231143208bfd0a2a16243cf87a10b2e17d40898b550a2e13c44e089bf0f9226e2089c30515be14540ec806507620b540f28633044601b45fe87670f4e1984466858f1b8617ec76c8901022510661b584178f0a103632c87a30f420bec3a5440b88920f0e054808286d7014401883e1185630dc320836b07c21e8c2cb87a10b2222221b5c36b186a165c2c4850f17d230ac30c80650ea20f0c5a183e99a860b621e1c0650f3e0ec416a81e50c6630bc3d38a6d08aa02a4168436b8efe136a18ec7670cc10b4601a82d5110e057a0eec20f1741055e30c86cd0eaa19844668dc31c7a15541e186e70dd62b4a078cc2f05a60772051c1a30d95)) (q (ReplayFast.packedGroup 6 0x1094175804b11b2211c5b28bfd0c7e1b342908130809701ec5d0402b8046016c01a84ad04ea012c0158051916e013e133896480571c2c31b805b00ca00ac5dd8c53000e2cbc0768e61161d00ae38586370b2e1624287802308ce12b4048804f005630ca027c05b00ca166c2c885890b2e001c53b84eb175a2c840768e610425012e02d8039886e01fa016c00b004601943d287a3159e2b5c55f865308ce184431b8adb005a00e450a88cf0fc6019c45b8007156e2aa407a84ba80732b3c31f8adf00ce22dc42386ca805b1d543b6876f15be2b2c30d8aba8017008c032800b159e2afc0168ab700722a9440888750fc60174554826704e900e601186af095a02440848964805b008c0058abf08ce2b3c31e86150d5e1a0c256809100ca0d4c1a4879f069e165c13d811b0072284c5528a8300b200ec365806111b2211c0448113027e2b7c56d82d502ae1b8c513400b804612b40488065006a016c0278615005a012c233803914b210dc02c821d00162c0431b8051161d016613d86af06a60d2402c404b84f6016c35783530692012c10e805984f209d2025c27b0d060d4c1a0825315ea11ac493402d80ca008c2568091005a18dc025805b02f901460b181f8809716242cb8ba11776119c52c843700962eb2016c04f006a008c256809100ca1e943d1861103d2002c11f8ba108ce0fc452c400b806a07a411186150046002c032802d08722bd40a1846b06521fc4789402d806a07a411185910b121e942cd835511da18f430a805b004601942338f1311ba163c6f588cd102233c450a8b13005a1d841ec8ae5086e28da027c02317da119c5f68023095a024403285890b2e296421b8c2b0e1618dc620804b8a1e00ae2758a768047002c02880ad0d06008c015804b02e63012025c62d05ea2b0c225857510ce02a40968c0c8057008c005802b180a012632787a30f4a18b4308402b8046014417a8bed009e00ac32d805905ea09d41338b2500921c2c31b8c4117a200940328341069e0b6c275877110ee21ec6ed87ff0aba01cc28d80e901d609b458284c103c500ae02880ad05ea008c0158c3f0cea2fb430e81131882012c61582db09d621d443b88db1c761e9c3b4868b0d1a17f42368223056e397c582404b85ea012a02ccc2b085e1c44389404f82aa0142015c49300a1008e005802300562f841788bf48057008c028802b001601640458c0d178e0834027405980b2022e09283a880b3044c0568615001601945618c0f0192370c466830518021db4330863f065e3042015c023001600ac606820f009f09a45d2402b8046014405680650056044c2498c530c2a370417582fb18ae18fc3aa86cd0cc202ec4658c331da210bc393851b04d900ae0118051092608445ec402380a2197402c812703d61b2c02880ad00b2022c0f5863d024e013c0d18dc3042202b430a806506820d3c5e180250056008c0908af0834718f433a88e30401013e056861500ca2aec02788cd0cc21dbc3b1877915b6068c565404f957e02b430a868300ca370c71e802b154a08fc1698e5f0c6e013c15b8adb0ef213ac42285fc83d7022c31e80ad0cea07ac46588e104031ba413a41138f461e7c31b8549022507ae056861500ca19843a884db03ca1d9c2068c5883cb1d4426d865d06c9022e093863d015a1854005806517c22e9456181e50116370c46686610ea2103426d853a811701940158af9047e022c72f8c0f05aa0b6459f41e584222f1a090c4650242078e11f80b90476397a093c0ad0c2a002c032812517c22e94093812d089230040f18bc70ef20ca44668dc31c7a00ac4058af9167e08fc2a48e5f181e0adc275889883c702b4005806519a6032460781639b861db44668328825b00d4357859b0b220994255405980a20164092812d041e2afa096c05100b218f405686150d06019401c812d041e2a940458adb02c6370c46686610ea21d542068ade82c718f403282d9155a0ec402784eb02ae23ec56f404f959610bc027412d84f61974365411b84b209d2064c00b17c202b434180650b12165c6698c0f05b22cfc09682d50a1e102c0f24059801602b4032861517c200e457c820f1586016408d8488815b002c03280c917c2302431983ff174a02b460281e3158600d40f582b7041a2f1c1978cd305aa30446078b3f0eaa058a0f1c0ad180a0ffc1078ba4815b18cc05640c985ea03240ecc147187505ce0928ace8193124c0aa83ff17e2312431e83ff03b22b4c01280650f4a1e8c1a0834f077609d432d8dc10e4a2464175874105f62dc4626806d019210bc617852102e5032632d87250b22165c13680c90a8907662198127128d04962198125128d05561a983491ba209d2028c00b17fe014460e81478c661c2a028c05117ca002c5ff82f5183218640328147184605540ec8bc903c6308419488cd1b8600ac57e823f03e708345d441e383b22f240058bff05ea080460c41d980162ffc17a8c19028e308c0aa8be50c3201946e0806711b20bac17d8b69184e1b3431f81d9184222dc5d4866111963b44393851b0a42240c60a8437041e2b1a0ecc63f0d9a186433a83010651051e0058bff0c6e1c2a089c515022501460058bff05ea3064048806500a22bf40f98c1d03b2051c61141d997ca11b40f18bc90f4e0762100c20d04222ea42128ac683b31e7c52d81d90422) (ReplayFast.packedGroup 6 0x2c011801f00622f2400284e9026606cc5d48049041a3062002c01f0046002c10280050c9e3062002c01f0046002c102802d0046007c0188bc903e6008c00f80350a922d04015800b078a0adc17b82230086019403e816b15fa3074013861506522334469858f165a1ff4789800502a20264004812f00e62da43908ac6806b007c0118031179200ac005820500ca19546108035065208340288c1c806b008c00f800b040a0f1415b802b1846185c4668e3d0dda1b3432c8c26806300ac01c8023003e305400583c50c7216242cb82d70762308c2898b4109de1e7c3d08a8b064a2a3c54687cb149500b632a8c20805700e4011801f182a002c10283c5005a2f2416b8c230eda1d5c015402d8eca1de4015cc270c96306200fc00b078a18e43d1879f003e152416b803100561d44386804f005a00d2027c00b003e00ac01883c505ae10f401a402b8016013c21380610056016c018800b078a007c2a482050c72010c03280591be1017639c854080b30adc2748211155a2b0c065865915bd013e027801f00160f14032879f0f42059c38180588057002c102863900ba1c2c015405d80160f1400f82d70a9200e410287a306821e7c1a7805d02ce155c21e873a80bb016c018800b078a007c2a48205056e0194274870300ce10f45a380cb00b9019e02780650f3e1e8402c405b80160f1400f82d7040a018402d864f17a1018600582f7087e04ac1e1405b80160f1400f82d70c72016c3858bc680b7007c00583c505ae2aec018863900ca1e943d1804d00b62f743d68297104613a4469813308f20eec71c832917b1016e00586590409013e018800b078a007c16b8549040a01940cb84e9098637b421f843d084e028c02d806115762f1c0268297009d018627485eb056e01841088aad15862b4c065856115be216432888d306522b5a030cacf180a013413b805d8cb2311202dc00b078a007c16b8031098637b421e82050eee2f4432c82ee806b1ddc3b98bd08063002c1e2801f05ae152401c8065179a00d4381805b006213340168c2b0eea29aa02dc01f00160f1401a870300720b5c5e6820500ca016c018c01f0072002c1e282d7179a00c46f6405b8f3e1e841e680590ebe1dd461b864b185501665348a730f9229c201ac03900160f1400f82d7179a059c018c43f087a2b2c1088c2a803f002c01c801f0c720ec42c485970a26010c6f8401f8016007c02186391be1007e01c800b040a0f1415b806509d2007c21f843d084e00d455d8bd1179a2f6c5e3876d0c2e0134018804f8cb22f7201ac00b040a1964005801f084e10f421f83c5007237e402780350d95013e2c885970a8231046158c05188a1dc428e89c4806b09ec01c800b078a007c21e8df9079a109c21f84e9006a08442c880390b2e150400582050c760f1415b879f07f22b6c56f8acb15861854366851d0dda29f454a818111e5007e00583c500720814032801f0092016402d800b05ee007c1a983410c7201bc129827304f637b42328211009d016e02c8bdb0f3203c202ccc4117a230ac3b889a50cb237e201cc00b078a0d041a7803900b210ec356405980b6008c02c8c1880b700e400583c506820d3c220880308210166011805b00b2308a02dc03900462f240058e8f0231016632e803900160f1431c8341069e1b7c1718507026638b40d986ca80a305ac5d440398046002c1e282d700a2308c01c82050cb2309c3aa86170d9a18e431d82b700ca19844668e3d0dda13a40998e2d03662b1c1078ba880a300e400582050cb21e943d186391c720f1416b863b056e010c032868f0876059c27480511892315c62986150f4e07943308e3f0bf90146005843b1bda1194021868f0072081432c83c505ae18ec17b822300ca01440368c590c2a3c4c3b387f10cc10146032800b08761e844d4403980160814327802305ee00e403a8c18809f002c102863b05ee088c03283f915b61e9c30a831d0fe217ea01cc00b078a0d541a482f70442008c0cd8c18806b0aec1778c3680631b3475e8e410dd900b6043866e8057193c6024023895a002c10286390b36164438586550941002e01184ad005609d4033805100561c2c309802d05ea002c011806500622fb45d8802508ce0f1c07e890c806300ac38586370c26370401682f5001601a4011806500621c3c6e188cd041e2eec36582fb177e18fc3aa866080630774005402d806200ac01a8c4900ce22dc0164035805a008c01582750d5e12b4027402d805a00ac0a38bb4805b00ac17a800b004612b4048820f014630ea005c023095a002c31682f508ae1e943d1802c8063008c2568091014500b632486108017002c015c023095a115c01184ad021d002e005802b005a051c569402d80b6051c018803900b200b40a38c2f0f461e9462486530c2218dc62684eb006a008c256809108d229da02cc7a50f462fc45fa86330097194c30840398072051c5f8403980ca18f40118619005a00e433088cd1b86204402d8147006100e601184ad01221d4406780390eda028c62640398f4a166c1aa85910b1230bc61a86330eaa23b461b40358b12165c28885490a1d00b602d8035007100ae0ec800b80ca002c016803500b600ac5f6807902162c940918117176203b4582402b80b600d40158bf500721e8c3d286530c2218dc2c68be917f2185402d80651b82)))) (q (q (ReplayFast.packedGroup 6 0x2e08a836b0022171c15e883d02de0dbc2f584d30e5600cc3c5878707720d140f9824b001500ce08a836b06de004445982bd0de20c7432281890cee08641ca819b06aa0ad42ef81390a8900461b58115107a1a5c2e380e9057a1bc40b7864511ea1e7c0c483af0472091c02d82f1026a029c008856d06220fcc0194011822a0dac32288f5107a091c02d816f0d2e0af40db828f00221bc427280650bd6134c3e281ea825b169c2d289b2810b025445487fb03ea3b0c042406f8b9e01bc096436b822a0d9603282f682bf1e4c3cb862902bd03c63c9879701e218a433586490c1a07aa129c1170f2d057e2ef87970a82399c1fa866a8023246c008815e849b094c319824c86af0edc08a43558b2e138c1ab435389c2138c1a7c6230c2101e62d4855900f10d363ec8952826f22fc1a180ab0e6a04da1a5c34b0fb21f5c54e410d8d8604321a5ca510fa6294a08ac115132d0b2e52a87cd14a104de27281370595045608a87d70fa21f642f581d306962a7436c8a9e8697007c4e743498b0a0fb2031c0630a950d1e7368e1c8683033c0ce411f8262047a19dc03b1c8d0cbe24c8528865b063441d432988be1284114810882a30c340a84179896626ba058c50b03121714058845f02f10a16142897a863b171c39c80e8815f02bc64c42498b0a092218bc69f0d3218420bcc48702f2122a039c8d1005601cc6c2430191260c043644033999e00cc22a43118cc61994308430787ea1ce42a34301856a188a057c0af0066016a053c15f0036029c02d42ff8736066a17dc31710250bde4e782f58f922732178c017001e057a177c80909710bb61bd809e85d7032400642e38cf6129a16ec5c7059504ee36b813b09cd033e34e80ce819b29343ec8a9281031e842f480cd09be08741d2808083f3085c0fc884885a70b4c1ee41e584fe085c0f242db8b6e13342b988d485b317b41f342358c4e08d216bc57302250b3e14782ce83ff085c0ff42d58d0608aa168c5e505a10b4e00984e685a3180439686ba859f0c943f442cb830603a2164c37b02de0f5c4a586350a05084e2f2819e83671af40d94137824a24f408441178e721cbc30840b789c214b2051c2a3062224b2040c3d307aa042410986d101021172047c5e30df206d2030c37d0156023c33c8118803317942e3879f031224cc15e883d030603a401e86f10df6094408481250b3e1a04273877b0032004c00b813700b602dc0308107022e028c252405f879a133c02f84868083171c0204213819a137c1a5419f8b7e067a03bc5e9026501062f2819e807b0df42e3803d00b6010403b83df0c62084a162c78b0a650aee2a884f4846b08d433342af8c6a118a087c347067e043a14bc3a3021d09de2dc85f684e71b8403341478b6e051a134c39f021d099626188b084bb1a54308413387320dc42e1813284b326044ae814b1339095e33c888084a318bc33d8610848b1b54299423f86761eac35a418186b2060211dc3190a0108ae04e859304d508961b8808e84431fec7618680843b1374066421386fa1b3a107c6290c4e118a0bfc013001e05fa106c7d10f922662005c00b00d504fe1c5813e8057104c01541638b6a058a0abc5b502ad08161b787e48407170c382407f868201fa100c00516f907fe1c4825c83f30e2430f41f386f224220f5c5df0dc9063e1a6818e83d3099c36341e586d20f2a0f1c005059d07761cf87c283b3117c26283b2836717840988600834717840cfc371073204ce0998e1483371e7c47241978efa1a020c9c9030e2d06061c282c9085905f618682628203173c080417386c603ea078c3ef01e105b626b806682d709f41d5413f82d204fa0b1c5d70ac617da0b0c0970325016e2e3805a82af15bc08941558e3e242a0a8c2a30db5051e26685f682870c34487410d8e86047a05ac10d04f1005623a8015001e02d2023c5df07de011a09fc5530e39046e1c383830236290a099c0cb0c0104c63a1873f0c2104be2ec85470a8a124c2c285f6825b173c071412b812e08c4119412787de2582092c7350de2042408f41238a9e135c2f78ebf09ed020622f80808243176c068411f8bc21a0208dcdcd141504662e3883d057a03a44984113898e067a087c5db0b7218040658dd880cf16b40a5806682131b0c0b040fd8bca386a07ac5330b0603e430040f19192399a076c407096e38cc4ca40eb8dfe149a074c37b045613946e280cf8d2e1842065c6511c323712064c73704a9012e33c804a8177173c4a085ee815b179423086bd094d00f601e849d07be18d421140ab8bc21cd4340402f8cde192c017866a8153075c11740a5814a02aa051c4c908b102462ed8680811717a470a40898726022203ec39900f9022618f816c80ff0d4c03f4087880e107c63a405986da016203fc005049d01f61b883b880f717b40d7406d86da01b203cc8a7107d01d61c5816903dd01ce2078c76803f0e9445f400b803e002a037c82f0bdd01b619283b880d3075c1438cfc80cf20fc39484f680cb0e6445f40618b8e047c02dc37d034d016618f84bc80a307a4172404386da010a027c5c308e5012637f837705c5010e154831f05c500e62dc88d4806b0a3c6da40318bc2167a016c5c30a6500ae20d8732804f19e433e82788047181430586a6803f080c00582071ac1002e6bb81ff1ac900262dc87b4800b) (q (ReplayFast.packedGroup 6 0x270c07c8719085a050c4188987104e0dcc0f088a3033105de26b83bd057505d618983aa82d7060c0648163015604bc2b58735117e1d6401f8347068604243c7862d05cd057e0e18962825f15ac39a812f0e6a02420a9c9cf0273265c3e589cc81171e841bb839d01160c7c0d2867f0e8a1144199815f0c660cf200cc37d107a0af404f862f0de2179400c8109032d04661ad838302d5042e41288a503bd02ee1b780bb116503d622d81f2819f0dcc37f819d09ca1a5c07a40bb852a072a01ac471006a07c40674033835a292200fc9af0176007c01980bb074203c42f581bb000e04b4085823701ca05d408c802303f504b66e68116824f27c43ec8a04823322ac48985870df61bc43628884821705dc13388f8817702ec4b340f185ee22fc04740bb806637344e780bb000e17ac3e882f7022e08744ba8925132e0dc404d87e1130e101414481d700d60b6426980bf0bbe0fbc0e582bd107a1bec12b86a68177273c0c380330f361f441c882f7022e265c1b888f5072a0a4c45989bb03820ee4036898f12c60c2c4c382a3115e03a41b1883f0dbe20942998da9066e160c1f38215017e04e432a8278815f25d41358962814f0a24054407f94121f34502407d93d21f644f2405d8bd60b2c29b87d9153d00ce4bd8119006616842d285a700ba068c541405d8066168c2d2811900ba01f447a89aa80fb00cc2d2807d0f9a26d203ec5a5136101760968033823201742f08e1501820194019892500fa068c0cf85c700fe258c13f821702561a0c48989cb0f82029a03fc00712e901f608c805d00ca023a019c9af006604640dd89668067046402e807d0346171c4b1811900ba01f403f84ad095e00cc4d1407f8b9e17840cf8065015e01fc10885ef1176209c135897480ff17841cc86010e861cfc0d1858b052a07b4067821b00fd02be2e785e1033e019405789bb042217bc45d8827107e09ac4b540af873203040328371052a230202ec05d139d01f608c8365011d01e6135809d046101764d7811900f20bd4003829b00fa0e5c05788f900b901f603c8007124a259c080897480f317343db8119015e0bd447a80790ada06ec0e084c907de03c44dd896712c6261c0a98825107d01e608c80af05ea23d41c785cd011a177c0dd81c11376268c4b38963095e02ec2f7807902ca22ec4c388270eb211cc135858512ea01f41a0410781aa07f2046c5eb041501f61fa87390a95011613f8a088067068c019812701a6035408885e11c2a01940608399044e02340d1858b06e201f4085810706561e7c0af81e30a1a12040224227852a1ebc195807c843b12cc49242119376156c4e5405f8b7a017a091c5cb0245012e449804a826b04d433b4127824e21b2040c18b010106d63d1821c81e70d2c0794105800e270a02ac05502090536186814c8247168c091412b86ce04aa0d7c5bf093506b63ec8a8082370e0408d415387220fbc2ef8da9122206bc0d680bf02ca054c46486af0d72152a09bc377066614ca078c19d08e603c472e82aa823325ec4cb8119024b1f5c4e641198fb206d44e588bf067202ac4d78183026e049435e811912ea140c16a8962824b1bec09241f387820efc3de41ed8f5e04c200fc01f03d7265c0dac7d1139d06ce13e8974803f007c0d8c99702e31f644e5415f86ee1c1c281403f8eb21c04308403b83da00fc01d805a809739540254139872a0c941aa87251b82152c3c2854280c7007403184be80bb22a402e413584ea3b2417c854680bb05dc3ce805c8017255c3e68952800f001c6e6800a822b373417b40af8f9a272a003c115000e21b40054007800e02ba03fc07f06de11fc1dc4127873206ca057c0af0017002c08bc9cb0f9a273a057c5df015e0454005836f0bd61e841cc86010d7a04c408b81270f5e023a093c81b0395045e35e85df022a0e6430086c300160dbc494808e815f086c04280c10f89029e4c38963131e028c4dd408f93961f4c4e64035851e08641b7803480c71a0c33640318f4200c202ec1770d22023a019c3ef1115002e08a836f0bd6002c0198219051e22cc40681ca806b00d419d824e806700cc2b6836b09ca089c2f5800b006609d42b6836b02de017439584d30106159c16484e500e6018c041815d04b2339c672821118b9018e0ce86ff0d2e045c3c8405d806604541b5836f06460b1405785850b0609d403181f480670454019836f024e002c2f581cb06d604541b780af006622cc0058325061605bc47a80650bd60e5c02e84d3014e1e3c36f896301d3263c4dd88f7130d01760c5805d01d204d40d88248815f1cbc05741358bbe06d40d08171060101762ef830707ea06c4464805c824f17ac005857a81e316142c1805c815f1ce43bf80ae814f19943318e670b320d4a019c03300163322019c11506de062c2f1839706ae00cc053836a815f033c28140a787de23c4053866301d2033c2c285030ef6057a053c4e50f2e1e6439e8739022e1bfc31183530606049a019c115072e0dbc1ab85eb06d605bc26984e5006600bc33580f103620c1a019c4e50f3e178c0c587970f3223bc39e8739022e1bfc067821b0c460d4c40d85230606127c4b04027851e08641b78723006900461ca821906de00d412680270d45002e08a836b11ea05bc15e85c7007a20f418e86f101d21a5c005856d06220fcc22a80af0a8d) (ReplayFast.packedGroup 6 0x170c014804a80ff177c26288ac80f3156403f400b92f6002c4c340458ada094a006c2d301ad002e022800b001a022c349808e808b01e44cb400b801601140db8962808b01e4005895b1336083432282ca8017002c0dd81ea8017002c49282f70e12007c2d48179022e07ac37f819d072e0c94341806d04f6028406385cd135e270c4ba80cb0089031e00f85a9136a271c4bc85cb018e011612085ef05ca22ec0a088270329002e02287cd05ee0ddc2e1816f0e8e11cc5028683001609fc050407f896a17ba022c2f706ee170c0b7874708e61a0c005807f008a0282065c54f1375031e2a789c0818b1a4c00640b98db2074a03cc07902e1028610b812a81131cc415840798fae0e9c4c3897b139a0ddc37f81eb033a0af41d2876b019e1a0c4b189af045625d2010c5d50f360e3410b836104d620946d48911066e214c1f382a1054e0a940b283090e321eec35986b104b60082013c385004d010e1e984b8802f0c7c154804310ca38740ad8089002e0282010c21706c201e401083e70d0e076c06380c50f7902de0b280d91bc902d622f85c3098a121204dc0db0bbe026a056c32505520dc407540a9898a02a204dc45f03b2167c27086c480cf0f54243404b88be0cb42ef84c503b21c5c02583f7013500c62f085c30f3e117c2628029065a0354052856504521a54033811e805317842e1879f08be131478e8717065a02b41fb80a50452042409884e1005200c2057c85504bd02a610185e50b863c7405686c30196042437b87a90369027e15784b8813b1a5434d8450813702942b2403b86fa171c430803a804f0d7401340998c0a07da033c6bd0f82042409880b680c7135c2a9827280c306cc4cb40539daa038a01ec6e300cd00d61518154804f20fc18c8db2804302743fb826a8023272400880210f6600f401381c5135e273c4b1897b006a272c07388f5130e26ec41f88251b5206fc0e3896709fe249201fc93b12cd00d63d989cf071e16c40c2879b057e1a5c00486df0d0616e40df81c712ce24942ea84ff013220c441988371072209c40f889d0fde24540b9819501f6261c1988709026e26ec31d8145029e268c08985690a9a270c38d84d70a4a1eec0f784f305d2160402986b101e9009e00482bf0c5e0dc42dc879f038e0e541478219040a018c0cd8245038a0b343628035056a004c4628026807b0afc34189af12ea00f44bd8217038a258c1b3807904fe071c492403d8f66273c4ba89af057e002431786a70cfa183c1b885b9072a071c492809b038a02bc412882b1b5220542ec81bf12ce0f9c05f80b5007a09ec25684c702b2040a010c011004226bc4cb8975007e027c07380c9130e263c1c0830d00c2258c0578263104a0a2c13e8da9124a25ec0de82fd12ce10b44e14061813e03244c780e7130e25d41be81b9107a0a5c4b3802300c225ec4e1827d0301027e4ba89af0b72272c6e6897b04fa0e0c04f89630456098c341831b1b8a0ddc4c3409f939637344bd8975135e0df441e82690d06263c18a811910d6212c45e809b013d00fe4ba8997135e273c054803f12c6039c4c38387047500fe073898712ea26bc2dc879f0312231c15e883d13761b7c37886830046094401f809f8386249201fc5ab070e0d6c04d828b0bb20b5c2cf89a309aa12c41de846f111e224444f87f3109e13e41d582b9045d00f62998dc50c5e1a9c33c82e28043004401e899712f60e0c140802101ce203c37e898713760c641ac83ab10d221ac6d48827107e258c0e181b905ba24944b384ff139d00864cb89cb004203a201ec01106f616e43cf82970432027c4d78997139e24941c3828d0172039c40786fd130e37144dd831906b21a0c1d5801d10d6209c3128963007a0b5c4d1808300e20ef401f8c6e81d31f3c4e7409f80220dec2dc8dc50d06007429986df038608644cb89630172039c04f898713760c6444680e905420bfa05cc37b052e02a64e789970f9e272a01fc5c9064d008641680158bb60882008c9c9135e00fc00886a9139a071c4ba8925038a02e44b180af105621340f2897b043e37344e787c713960a2449281e512f60e5404d868900420da46528079045e0ed41db821503aa329c33880a9040e020c4c38cab0a120c42008c9af038a01ec0e38925139a258c3c488250fd621446d4836f01f2273c3e384ff07ce272c4bd80bf072a0a3c10c80111166005207cc9250afe04846e686af0e3225ec1c680c30b3a270c0608735131e272c130833505f501ee0df8966807f054c4e489cd132e1f544e5803f00f6259a055cdcd12f501ee06481b912c626bc0de89250c4a209c435898f07020d7c2ee828502e900fe064898f135e00fc4ba868900f624946e6809b051625ec45e80c303f101ee4ba80c900f60bf44bd822b02bd01ee4c789c3085a20c441381c3015d00fe064898f070226bc2d7835f01f224946e6828512f6030c01f89c30ba610b40c08831130e209c44e83730c4a258c2dd82d7134612c403d8093034e0dd40a08177137500fe0c180c9131e0e04055812f0ad61cd435e8165035605346d4898710d200fc1d5830b0f2503e60d480c9131e26bc2d7835f0386258c07c897b028610b44e180ab117e132c35e833902d6058c4c381511375050e1c08da910d20c4c14083aa81f3070c4b180c9131e176c1d1821905220bf445a86bf0c02))) (q (q (ReplayFast.packedGroup 6 0xc2037c0e70015006e00d800a80930a64024829c80db131c445811280af196c327802a8003008c00288950002015a015c4530056268a003c45f0412001c0d7806c808313ec1a4403f898601042b2803f047901b608785db0f4213f415e81c880cf059c16f40659a121e9c6864063812a179422f84c50306041c2514061838e002a02ec5b9001500662db845f0031016e34d825c8093012400840518bb215ac13b404980160444148827504c900ae02480730056021a025c529126d00be3c9802f0f3101260398049082a0ff463f404998f210246c3404788ca0042022c0a3008a270c49d807a808b002c4e5801b80360042020c4c30b6e0bbc0bd403f92be240c132403b871a030c057859c806b0824008403389860042018c4451c5500a6061838d11d614fc02e4005800a03b2011c005096d007e1b38160803715ac1044011800a004200cc5d90b3d002e00289c8800f17942628031000e006c0288f1c800f00c400d80a8800b00144c3801903d600d4020806100920064005802900c625d42d1800702de06dc4e1803f0046259c00f854f12f617bc10288b9064636a4216898e803f168c005801f0046259c01989c2806b018c2d1802900c2010441e8683057a1b7c00c800b006a007c01189c3007e153c09185ef028222ec02d884b0126029a01ac041036e259c00c89cf0b9a018c014806100820af436f804900760c2c191898f00ce00d442b885d138636a442f83e700f202fc02389a2807700644e78061009208940eb80630b4600a415b8041044600ec41e8683057a1b7c47a800b00ca016c0a0890700da270c022808d1346012c038897b18c607c4187898e80db168c2a784d7024613dc44d88a11b5221341f380ef014d019611281d70d06024c23e8483014e01ac42484b51b52268c1f380450cc60fc405f800308a5010602080610032002c4b185a900c620fc41388bb12ea001c082816f007e153c01185ee80c7012403088f5137501061b080290092018447a8963012e08cc4158829109a20841448041029626ea030c01905ed012600c81168083075c053822d0d060cd41638912807f172c2e689c68067153c037402192be09ba00cc033007e008400585eb0172002c2f58019039d00ce019803f9b9a00fc0628020807f008403289c3007e263c2f280d10e320bcc4b3403f82920082014c00b1249008601085eb01e600a436c800b03a500a62f5802100160742010c021011e01dc014801f138500a6010808f0bd2067c0db801712c5008604780411992002e0148117004200fc00581a30b86007a01fc08f0053008401f800b00920dc401483b9072a22cc0424049807e00841b8800b003e170c299878b075a00a4459864d0f3e012409a4029804200fc005801f05260444014403f85ee0084032800a804306c40f5800b006624cc00f400b9386008408b800b007e0e54149806d130e01fc005803f03760a4c010806111ea0bda030c96300c223e417b40619376259c49d898e807f07ac010cdcd0015005e4e580631375002e0308117002e261c005807d11ea0dc4030807f007e0e4c19188f903760a544b1801712f6273c06589bb12ce05b401086df005900fe005807d11ea01fc4b1800b131e26ec0dd803e80fb0bdc030c017130e002c030807d00fe258c4e58063042626ea03ec08f00c3052435b800b806601fc4cb8963036207ac0a4807d05da3484005811b106a25ec4c7806112ea05f44d7407d811601f44b3408b801606941d28719137602dc085883e807b135c01e407f838207ac03f8019036101fe0e0803280fb00144c3898f12c624ec4dd4021935e061c4c3802112e901e62d180788047008c00840318b7a00c200bc2b7002d01a62f28328808b0dc4112864d0e8e1a54331804480cf0d840eb830f0581006e262801a80a30cfc0da810907a61a6c05a404f863201a2024c0db013601fc1a884748063063426f8098800b0adc00b81150062001415b80170bd601246e681ea80930ddc192839501be1f82002c2b7002e00c400282cf074207ac0678032800b001415b80170e120452002c2b7002e00140dd85dd03d5001601882b7002e001432281b7006500166e685eb05ee1bfc1bb85e7046e03941d0818b03a60c946e6819d08e6013c0028587055a01443fa86270d89001619082a903a60db41dc884107b60b84002804880a31e643c88539014205fc70e8050809f219437a404985520db46ef4031856e04b400b4023843a05e448f40178062002c045807d002e17ac17b864500ce005c17b8325009e008c1a180490c8a23d443981f4804717ac3f08473033a01b40948111052a008c72e81a080fb002c045803100fa005e08b80a506da023c38481c1002e259c4e5898f027e26ea052c5eb0396010404740a18c1218143a74067817602b200bc7f9002d006e2de845f01aa034c0528067003502663d085e50951022e019800b0bd607342e38473036100c601889c280fb21b40a480fd01320422018c031003e013c2ef801f073204cc078404f809e0bda02ec27f04bd013e0278116809712d403740318062270c00f804f006704944cb403192f6002c0668033003e17ac079803100b900ce2f581cf000e049c03e805d0bd603cc2e3883d009600cc1a6404b8bd603cc41e85c7000e049c02e893f006704040198695021a04da014c5df0f3e) (ReplayFast.packedGroup 5 0x51a006c01b039215fc09086510f6e176c00885b7001a1a0c34c869f08be0074714401b939e00440b785b7027207141b7801505ae08242a685710ad6008c4e789c30022117c2ec8015027207142db801b12f6259c49289cd12c626ec061828302b200f407f89870126063c0338dd68037270c09c8323064a006a011c01102de270c2a68015139e04e410282cf0646006e00d871f001d00564e789cb0f8e2732006c9cf0bb600442db8005001a030401985f70af2010c0ee400d939e00546e689ce800b273c002800b1b9a003200dc9591316264401e897c801f263c4b389c300ea26ea006c0110192018c2ed801105b603243d0800d098602c40e487fb0afd0036008800d073207142bf85db05b616dc00d82d1098608a4403895f032500364ba897b0036270c06485db032224940068dd906fe003c4b38169131d003e4c789670856030c0ff400d8d5e00ec4b34005939e002c2ee82ea8007014c475400180de261c00580110986004400082250c1a002c457806111ea0afc326879f00a2000c2b9808300ae17c400640018022002c4cb8023004a0004005801102de0a7c4cb804909a201bc0118327005e19342e1879f18ca00b4002833f07a2000c2b98027047e0acc2ca811d0222371c046800f00960992013c011000201240378027064d00be1388089004f07c402d402380160044000816f053e06f413d81c3023a008c2b886fd00be00ba011c96712c6009c4dd400180160044037816f0c9a079c0118997130e00440b7897503ae0a1c00040238046004400480258f160822011c06f004623d447c81c5131e261c4dd804512c5008e008864d00de05bc0f38997130e013c4ba40058d2a3192000c001000700d4005400180f600040018d00800300c4683800118c201ac02680470009000e000803118c200dc0358d07085233fc012801108ca387c4828022800300c46838037086e340400585690006110c67f806b00aa32442348000806f00c4683803718c201cc035808519fe01f4680820116f609b42488477002100de18280311a0e01ac03f807919fe2e246804031812a34040328c61089a002c03d806b00ee33fc01880370ac60b0c001407b8bea002a032c00b011e0254680807b001615cc2f980970c4e18a410780651399025e71286691a16192c68780911039025621a800b0cde15ac136408f8bea01aa046c5710ae6205a036c56907de01b2045c573028d021e369805a80470fec01140858836268a03fc413134501f620789a280f710244d14079880e268a03bc3fd134501ce20f89a28003101c000403b84fe00ea003c7b3000d017602e813680e314f409d40318c56)) (q (ReplayFast.packedGroup 4 0x9b41324009801607140158011038e003400a85b7007e130c000800906e21a542bc8505125e375c01080568037002c0df800b038a258c4e787b3139a16cc0124015801607144b18015139e1ecc4e685b3004d005600581c512c600443db81c70056008c492801b12ce05044ba801f104a36a427f83e712f602fc132823d098608241fa86c102c615ac0ae805d0029008e01189bb00521edc00581c512c616b400885b7038e24940158967001a17541c88975000623ac4bd88251b5224441f380bf04ca08f4036820907ea1b04357856b0f76272c00a875b0f3e002402e832f1cf6261c0a58b44805706fc0054029801607144b185ad139e009e0df8025801615fc35781c7124a07144b18967001a25d401480aa8047002c2b18034803b27344cb87b7000a1f544e540138bb61e842db818b08be167c05e81a50a56127c32886d70e9a06f42ed85b70372130c0ee80dd01c201a400e856f079e21bc4918013062e02ca00ec3a50af2157c0408041046a00aa006c01b0bb61e8400885b703920e642bf812106de194400681470ade15a44e1801d08be167c01186d7062d008e26685db0f4216dc2cf88fd10de1b5c1e7813d069d007600885db028e15a42b7854d02421c641b783990f6e001400e83b912c6003c00b831f130d007600885db0486) (ReplayFast.packedGroup 3 0x2001400181388003001400189970f9e00044e540058022117c00585d9000616dc4e7801d021e0014227809106721b0c6e2808700590016008800b139e000c00e80090f42043c00c84c30072153400380050e3214ac038800f002603da004c4c30b6e095404e809f03b9000e00580110412002c2f8801b0056259c00a89c30ba2002c0e289630022071c492800d12ea00240ab808b1376005c4e5813f0b5a261c4c7800300b207a44bd40098056259c0058011038e24940e2800d12ea006c1c880151386258c00489cd07c620946d48431017e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27578 : (runProg 6 (evenMask 217) (s27578,get4 s27578 0) p27578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h76 h80 h83 h84 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s27578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1001 20),(R (R Z5495 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1821,Z6576,Z1821,Z1821⟩,(R u49 Z2499 49)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3645,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1206 20),(R (R Z5811 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1968,Z6857,Z1968,Z1968⟩,Z2731⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u83 Z1401 83),Z6076,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2174,Z7503,Z2174,Z2174⟩,Z2987⟩,⟨⟨(R Z563 u76 76),(R (R Z4981 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1554 29),Z6362,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2312 45),Z7724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3086⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1091 u81 81),(R (R Z5613 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1838,Z6616,Z1838,Z1838⟩,(R u49 Z2530 49)⟩,⟨⟨Z269,Z3712,Z269,Z269⟩,⟨Z1254,Z5875,Z1254,Z1254⟩,⟨(R u103 Z2024 103),Z6955,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2780⟩,⟨⟨Z395,(R (R Z4744 u12 12) u76 76),Z395,Z395⟩,⟨Z1443,Z6144,Z1443,Z1443⟩,⟨Z2199,Z7520,Z2199,Z2199⟩,Z3020⟩,⟨⟨(R u80 Z711 80),(R (R Z5016 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z6456,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z7835,Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R (R Z5698 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1858,Z6664,Z1858,Z1858⟩,(R u49 Z2578 49)⟩,⟨⟨Z302,Z3765,Z302,Z302⟩,⟨Z1329,Z5994,Z1329,Z1329⟩,⟨(R u103 Z2057 103),Z7091,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z459,Z4859,Z459,Z459⟩,⟨(R u93 Z1488 93),Z6204,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2236,Z7540,Z2236,Z2236⟩,Z3038⟩,⟨⟨(R u80 Z817 80),(R (R Z5041 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1730,Z6494,Z1730,Z1730⟩,(R u109 Z2362 109),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1174 u19 19),Z5771,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6794,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2649 u56 56)⟩,⟨⟨(R u103 Z344 103),Z3818,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,Z6030,Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z7209,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2962⟩,⟨⟨Z510,(R (R Z4915 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1505 29),Z6252,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2268 u12 12),Z7635,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3060⟩,⟨⟨Z927,(R (R Z5174 u56 56) u120 120),Z927,Z927⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,(R u109 Z2420 109),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1005 20),(R (R Z5505 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1825,Z6584,Z1825,Z1825⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z221 65),Z3660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1213 20),Z5840,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1973,Z6876,Z1973,Z1973⟩,Z2754⟩,⟨⟨Z382,Z3861,Z382,Z382⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,⟨Z2178,Z7507,Z2178,Z2178⟩,Z2991⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4988 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z6370,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z7742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z5634 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1846,Z6630,Z1846,Z1846⟩,(R u113 Z2550 113)⟩,⟨⟨Z282,Z3725,Z282,Z282⟩,⟨(R u93 Z1281 93),Z5960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2028 103),Z6989,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u80 Z399 80),Z4758,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1461 u84 84),Z6152,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2217,Z7525,Z2217,Z2217⟩,Z3024⟩,⟨⟨Z724,(R (R Z5020 u12 12) u76 76),Z724,Z724⟩,⟨(R u64 Z1624 64),Z6464,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u45 Z2333 45),Z3201⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R (R Z5721 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1862,Z6676,Z1862,Z1862⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z322 u39 39),Z3774,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨(R u103 Z2063 103),Z7122,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z2835 u120 120)⟩,⟨⟨Z476,(R (R Z4872 u56 56) u120 120),Z476,Z476⟩,⟨(R u93 Z1492 93),Z6214,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2240,Z7544,Z2240,Z2240⟩,Z3046⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R Z1736 u33 33),Z6504,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2381,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨(R u83 Z1181 83),Z5780,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1937,Z6803,Z1937,Z1937⟩,(R (R Z2676 u84 84) u120 120)⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1359,Z6046,Z1359,Z1359⟩,⟨Z2136,Z7275,Z2136,Z2136⟩,Z2968⟩,⟨⟨Z531,(R (R Z4952 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1509 29),Z6264,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2273,Z7670,Z2273,Z2273⟩,(R u64 Z3064 64)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5307 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6544,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u109 Z2424 109),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),Z5553,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1829,Z6596,Z1829,Z1829⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z244,Z3679,Z244,Z244⟩,⟨Z1230,(R (R Z5853 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u103 Z2004 103),Z6947,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2758 u56 56)⟩,⟨⟨(R u80 Z387 80),Z3880,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1417,Z6094,Z1417,Z1417⟩,⟨Z2184,Z7512,Z2184,Z2184⟩,Z2995⟩,⟨⟨Z671,(R (R Z5000 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1569 29),Z6382,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2320 109),Z7761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5643 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1850,Z6638,Z1850,Z1850⟩,(R u113 Z2554 113)⟩,⟨⟨Z293,Z3732,Z293,Z293⟩,⟨(R u93 Z1293 93),Z5968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,Z7054,Z2043,Z2043⟩,Z2802⟩,⟨⟨(R u1 Z420 1),Z4806,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1469 29),Z6178,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2221,Z7529,Z2221,Z2221⟩,Z3029⟩,⟨⟨(R u80 Z755 80),(R (R Z5026 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1643,Z6472,Z1643,Z1643⟩,(R u45 Z2338 45),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R (R Z5747 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1866,Z6684,Z1866,Z1866⟩,(R u113 Z2612 113)⟩,⟨⟨Z329,Z3797,Z329,Z329⟩,⟨Z1345,Z6010,Z1345,Z1345⟩,⟨Z2071,Z7155,Z2071,Z2071⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4894 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),Z6224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2244,Z7549,Z2244,Z2244⟩,Z3052⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5092,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1751,Z6512,Z1751,Z1751⟩,(R u45 Z2394 45),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3632,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1190,Z5786,Z1190,Z1190⟩,⟨Z1950,Z6834,Z1950,Z1950⟩,(R (R Z2680 u84 84) u120 120)⟩,⟨⟨Z359,Z3835,Z359,Z359⟩,⟨(R Z1382 u19 19),Z6060,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2156,Z7312,Z2156,Z2156⟩,Z2973⟩,⟨⟨Z551,(R (R Z4959 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1530 93),Z6276,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2280,Z7694,Z2280,Z2280⟩,Z3068⟩,⟨⟨(R u83 Z980 83),(R (R Z5460 u56 56) u120 120),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u103 Z1797 103),Z6552,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u80 Z2468 80),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5598,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z6608,Z1833,Z1833⟩,(R u49 Z2525 49)⟩,⟨⟨Z262,Z3696,Z262,Z262⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5864 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2015 103),Z6951,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2770⟩,⟨⟨Z391,(R (R Z4736 u12 12) u76 76),Z391,Z391⟩,⟨(R u20 Z1424 20),Z6116,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2188,Z7516,Z2188,Z2188⟩,Z2999⟩,⟨⟨(R Z695 u16 16),(R (R Z5010 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z6396,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2324 109),Z7809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R (R Z5668 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1854,Z6654,Z1854,Z1854⟩,(R u113 Z2558 113)⟩,⟨⟨Z297,Z3758,Z297,Z297⟩,⟨Z1321,Z5986,Z1321,Z1321⟩,⟨(R Z2052 u39 39),Z7086,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨(R u65 Z446 65),Z4820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z6192,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z7534,Z2225,Z2225⟩,Z3033⟩,⟨⟨(R u80 Z807 80),(R (R Z5037 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1654 u128 128),Z6482,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u109 Z2358 109),(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3566,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1148,(R (R Z5757 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1870,Z6704,Z1870,Z1870⟩,(R u113 (R u83 Z2616 83) 113)⟩,⟨⟨(R u103 Z335 103),Z3811,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,Z6018,Z1349,Z1349⟩,⟨(R u45 Z2090 45),Z7204,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z506 u76 76),(R (R Z4909 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),Z6240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2253,Z7555,Z2253,Z2253⟩,Z3056⟩,⟨⟨(R u20 Z897 20),Z5120,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1760 u97 97),Z6520,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u109 (R u103 Z2410 103) 109),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3639,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1198,Z5800,Z1198,Z1198⟩,⟨Z1962,Z6842,Z1962,Z1962⟩,(R u113 Z2708 113)⟩,⟨⟨Z366,Z3848,Z366,Z366⟩,⟨(R u83 Z1394 83),Z6068,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2161,Z7318,Z2161,Z2161⟩,Z2979⟩,⟨⟨(R Z559 u76 76),(R (R Z4965 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1534 93),Z6288,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2292 u76 76),Z7707,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3072⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u84 84),Z5475,(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨(R Z1815 u97 97),Z6560,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2490 49),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1002 20),(R (R Z5499 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1822,Z6578,Z1822,Z1822⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3647,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1207 20),(R (R Z5812 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1969,Z6858,Z1969,Z1969⟩,Z2734⟩,⟨⟨(R Z379 u16 16),Z3855,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1402,Z6078,Z1402,Z1402⟩,⟨Z2175,Z7504,Z2175,Z2175⟩,Z2988⟩,⟨⟨Z618,(R (R Z4984 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1555 29),Z6364,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z7725,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3087⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5616,Z1095,Z1095⟩,⟨Z1841,Z6620,Z1841,Z1841⟩,(R u49 Z2531 49)⟩,⟨⟨Z270,Z3715,Z270,Z270⟩,⟨(R u29 Z1255 29),Z5954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2025 103),Z6957,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u80 Z396 80),(R (R Z4745 u12 12) u76 76),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1446,Z6146,Z1446,Z1446⟩,⟨Z2209,Z7522,Z2209,Z2209⟩,Z3021⟩,⟨⟨(R u80 Z713 80),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1594 93),Z6458,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2330 45),Z7844,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R (R Z5704 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1859,Z6666,Z1859,Z1859⟩,(R u49 Z2586 49)⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨(R u103 Z2058 103),Z7092,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z465,(R (R Z4864 u56 56) u120 120),Z465,Z465⟩,⟨(R u93 Z1489 93),Z6208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2237,Z7541,Z2237,Z2237⟩,Z3042⟩,⟨⟨(R u80 Z818 80),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1733 u33 33),Z6496,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u109 Z2363 109),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3585,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1175 83),Z5772,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6795,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2662⟩,⟨⟨(R u103 Z345 103),Z3820,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z7213,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2965⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1506 29),Z6254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z7638,Z2269,Z2269⟩,Z3061⟩,⟨⟨Z929,Z5213,Z929,Z929⟩,⟨Z1774,Z6538,Z1774,Z1774⟩,(R u109 Z2421 109),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1006 20),(R (R Z5528 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,Z6586,Z1826,Z1826⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z226 65),Z3661,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,(R (R Z5847 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1974,Z6887,Z1974,Z1974⟩,(R Z2755 u56 56)⟩,⟨⟨(R u80 Z384 80),Z3866,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1413,Z6086,Z1413,Z1413⟩,⟨Z2180,Z7508,Z2180,Z2180⟩,Z2992⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4995 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z6372,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z7743,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5637,Z1114,Z1114⟩,⟨Z1847,Z6632,Z1847,Z1847⟩,(R u113 Z2551 113)⟩,⟨⟨Z286,Z3726,Z286,Z286⟩,⟨(R u93 Z1286 93),Z5962,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z7022,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2785⟩,⟨⟨Z402,Z4799,Z402,Z402⟩,⟨(R (R Z1463 u76 76) u84 84),Z6154,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2218,Z7526,Z2218,Z2218⟩,Z3025⟩,⟨⟨(R Z745 u16 16),(R (R Z5022 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),Z6466,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u45 Z2334 45),Z3202⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5734 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1863,Z6678,Z1863,Z1863⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z323 u39 39),Z3793,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z6004,Z1336,Z1336⟩,⟨(R u103 Z2065 103),Z7125,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2893⟩,⟨⟨Z478,(R (R Z4885 u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1493 93),Z6216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z7546,Z2241,Z2241⟩,Z3047⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R Z1737 u33 33),Z6506,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u45 Z2383 45),(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3615,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1184,(R (R Z5783 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1940,Z6824,Z1940,Z1940⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z354,Z3824,Z354,Z354⟩,⟨Z1360,Z6048,Z1360,Z1360⟩,⟨Z2150,Z7285,Z2150,Z2150⟩,Z2969⟩,⟨⟨(R Z533 u12 12),(R (R Z4953 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1510 29),Z6270,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2274,Z7680,Z2274,Z2274⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5420,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6546,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2435,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 (R Z1013 u19 19) 20),(R (R Z5555 u56 56) u120 120),(R u20 (R Z1013 u19 19) 20),(R u20 (R Z1013 u19 19) 20)⟩,⟨Z1830,Z6602,Z1830,Z1830⟩,Z2522⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z1235,(R (R Z5857 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u103 Z2009 103),Z6948,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2760 u56 56)⟩,⟨⟨(R u80 Z388 80),Z3881,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u20 Z1418 20),Z6096,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2185,Z7513,Z2185,Z2185⟩,Z2996⟩,⟨⟨(R Z692 u16 16),(R (R Z5001 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z6386,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),Z7770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5649 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1851,Z6640,Z1851,Z1851⟩,(R u113 Z2555 113)⟩,⟨⟨Z294,Z3733,Z294,Z294⟩,⟨(R u93 Z1299 93),Z5974,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,Z7083,Z2045,Z2045⟩,Z2805⟩,⟨⟨(R u65 Z434 65),Z4807,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z6186,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2222,Z7531,Z2222,Z2222⟩,Z3030⟩,⟨⟨(R u80 Z757 80),(R (R Z5027 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),Z6474,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u45 Z2339 45),(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1145,(R (R Z5748 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1867,Z6692,Z1867,Z1867⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z330 103),Z3799,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1346,Z6012,Z1346,Z1346⟩,⟨(R Z2082 u120 120),Z7156,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z485 u12 12),(R (R Z4898 u56 56) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1497 93),Z6226,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2245,Z7550,Z2245,Z2245⟩,(R u64 Z3053 64)⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z5093,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1755,Z6514,Z1755,Z1755⟩,(R u45 Z2395 45),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u83 Z1191 83),Z5787,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1956,Z6836,Z1956,Z1956⟩,Z2681⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨Z1383,Z6062,Z1383,Z1383⟩,⟨Z2157,Z7313,Z2157,Z2157⟩,Z2975⟩,⟨⟨Z554,(R (R Z4960 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6280,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2285,Z7700,Z2285,Z2285⟩,(R u64 Z3069 64)⟩,⟨⟨(R u83 Z981 83),Z5464,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1799,Z6554,Z1799,Z1799⟩,(R u80 Z2474 80),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3418,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),Z5599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6610,Z1834,Z1834⟩,(R u49 Z2527 49)⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5865 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2020 103),Z6952,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2777⟩,⟨⟨Z392,(R (R Z4739 u12 12) u76 76),Z392,Z392⟩,⟨Z1426,Z6122,Z1426,Z1426⟩,⟨Z2189,Z7517,Z2189,Z2189⟩,Z3005⟩,⟨⟨(R u80 Z708 80),(R (R Z5011 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),Z6450,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z7810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5670,Z1127,Z1127⟩,⟨Z1855,Z6656,Z1855,Z1855⟩,Z2575⟩,⟨⟨Z298,Z3759,Z298,Z298⟩,⟨Z1322,Z5988,Z1322,Z1322⟩,⟨(R (R Z2053 u39 39) u56 56),Z7087,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u65 Z447 65),Z4828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z6194,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,Z7536,Z2230,Z2230⟩,Z3034⟩,⟨⟨(R u80 Z811 80),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1712,Z6484,Z1712,Z1712⟩,(R u109 Z2359 109),Z3237⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5759,Z1158,Z1158⟩,⟨(R u45 Z1880 45),Z6726,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 (R u83 Z2617 83) 113)⟩,⟨⟨(R u103 Z336 103),Z3813,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1352,Z6020,Z1352,Z1352⟩,⟨(R u109 Z2110 109),Z7205,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z507 u76 76),(R (R Z4910 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1502 29),Z6246,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2254,Z7558,Z2254,Z2254⟩,(R u64 Z3057 64)⟩,⟨⟨Z900,Z5150,Z900,Z900⟩,⟨(R Z1761 u97 97),Z6524,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u109 Z2411 109),Z3317⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1201,(R (R Z5803 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1963,Z6845,Z1963,Z1963⟩,(R u113 Z2713 113)⟩,⟨⟨Z369,Z3850,Z369,Z369⟩,⟨(R u83 Z1395 83),Z6070,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2164,Z7390,Z2164,Z2164⟩,Z2983⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z6354,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2293 u76 76),Z7709,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3080⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u84 84),Z5476,(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨Z1818,Z6562,Z1818,Z1818⟩,(R u49 Z2491 49),Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),(R (R Z5503 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1823,Z6580,Z1823,Z1823⟩,(R u113 Z2506 113)⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨Z1209,(R (R Z5813 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1971,Z6864,Z1971,Z1971⟩,Z2742⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R u83 Z1404 83),Z6080,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2176,Z7505,Z2176,Z2176⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4985 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z6366,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z7733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5618,Z1107,Z1107⟩,⟨Z1843,Z6622,Z1843,Z1843⟩,(R u49 Z2532 49)⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨(R u29 Z1260 29),Z5956,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2026 103),Z6977,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u80 Z397 80),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1452,Z6148,Z1452,Z1452⟩,⟨Z2210,Z7523,Z2210,Z2210⟩,Z3022⟩,⟨⟨Z714,(R (R Z5018 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1595 93),Z6460,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2331 45),Z7846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨Z1136,(R (R Z5713 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1860,Z6668,Z1860,Z1860⟩,(R u49 Z2587 49)⟩,⟨⟨Z314,Z3769,Z314,Z314⟩,⟨Z1331,Z5998,Z1331,Z1331⟩,⟨(R u103 Z2060 103),Z7093,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z466,Z4869,Z466,Z466⟩,⟨(R u93 Z1490 93),Z6210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,Z7542,Z2238,Z2238⟩,Z3043⟩,⟨⟨(R u80 Z819 80),(R (R Z5044 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1734 u33 33),Z6498,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u109 Z2364 109),Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1179 83),(R (R Z5775 u56 56) u120 120),(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1924,Z6798,Z1924,Z1924⟩,Z2668⟩,⟨⟨(R u103 Z346 103),Z3821,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,Z6036,Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z7240,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2966⟩,⟨⟨Z512,(R (R Z4918 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1507 29),Z6256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2270,Z7661,Z2270,Z2270⟩,Z3062⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5264 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6540,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u109 (R u103 Z2422 103) 109),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3386,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1007 20),Z5545,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,Z6588,Z1827,Z1827⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1218 20),(R (R Z5848 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1975,Z6903,Z1975,Z1975⟩,(R Z2756 u56 56)⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1414,Z6090,Z1414,Z1414⟩,⟨Z2182,Z7509,Z2182,Z2182⟩,Z2993⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4996 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z6374,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),Z7749,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,(R (R Z5639 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1848,Z6634,Z1848,Z1848⟩,(R u113 Z2552 113)⟩,⟨⟨Z289,Z3729,Z289,Z289⟩,⟨(R u93 Z1287 93),Z5964,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z7029,Z2030,Z2030⟩,(R Z2786 u120 120)⟩,⟨⟨Z406,Z4803,Z406,Z406⟩,⟨(R (R Z1464 u76 76) u84 84),Z6156,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2219,Z7527,Z2219,Z2219⟩,Z3026⟩,⟨⟨(R Z747 u16 16),(R (R Z5023 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1638 80),Z6468,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u45 Z2336 45),(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z5739 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1864,Z6680,Z1864,Z1864⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z324 u39 39),Z3794,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1337,Z6006,Z1337,Z1337⟩,⟨Z2067,Z7126,Z2067,Z2067⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z481 u12 12),(R (R Z4890 u56 56) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1494 93),Z6218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z7547,Z2242,Z2242⟩,Z3049⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1749,Z6508,Z1749,Z1749⟩,(R u45 Z2385 45),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3619,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u83 Z1186 83),(R (R Z5784 u56 56) u120 120),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1943,Z6826,Z1943,Z1943⟩,(R Z2678 u84 84)⟩,⟨⟨Z356,Z3825,Z356,Z356⟩,⟨Z1370,Z6054,Z1370,Z1370⟩,⟨Z2151,Z7310,Z2151,Z2151⟩,Z2970⟩,⟨⟨(R Z536 u12 12),(R (R Z4956 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z6272,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2276,Z7690,Z2276,Z2276⟩,Z3066⟩,⟨⟨(R Z934 u81 81),Z5425,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6548,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u64 Z2452 64),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5591,Z1042,Z1042⟩,⟨Z1831,Z6604,Z1831,Z1831⟩,(R u49 Z2523 49)⟩,⟨⟨Z251,Z3690,Z251,Z251⟩,⟨Z1241,Z5860,Z1241,Z1241⟩,⟨(R u103 Z2010 103),Z6949,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2768⟩,⟨⟨Z389,Z3885,Z389,Z389⟩,⟨Z1420,Z6108,Z1420,Z1420⟩,⟨Z2186,Z7514,Z2186,Z2186⟩,Z2997⟩,⟨⟨(R Z693 u16 16),(R (R Z5002 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z6390,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z7789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,(R (R Z5659 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1852,Z6644,Z1852,Z1852⟩,(R u113 Z2556 113)⟩,⟨⟨Z295,Z3741,Z295,Z295⟩,⟨(R Z1304 u81 81),Z5982,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2048,Z7084,Z2048,Z2048⟩,(R Z2809 u56 56)⟩,⟨⟨(R u65 Z440 65),(R (R Z4809 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z6188,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z7532,Z2223,Z2223⟩,Z3031⟩,⟨⟨Z776,(R (R Z5028 u12 12) u76 76),Z776,Z776⟩,⟨(R u80 Z1646 80),Z6476,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u109 Z2356 109),Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z5749 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1868,Z6694,Z1868,Z1868⟩,(R u113 (R u83 Z2614 83) 113)⟩,⟨⟨(R u103 Z333 103),Z3800,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,Z6014,Z1347,Z1347⟩,⟨Z2083,Z7165,Z2083,Z2083⟩,(R u113 Z2928 113)⟩,⟨⟨Z504,(R (R Z4899 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1498 93),Z6228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2247,Z7553,Z2247,Z2247⟩,Z3054⟩,⟨⟨Z883,Z5096,Z883,Z883⟩,⟨Z1756,Z6516,Z1756,Z1756⟩,(R u45 Z2398 45),(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z174,Z3635,Z174,Z174⟩,⟨(R u83 Z1192 83),Z5788,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1957,Z6839,Z1957,Z1957⟩,(R u49 Z2682 49)⟩,⟨⟨Z363,Z3843,Z363,Z363⟩,⟨(R u83 Z1388 83),Z6064,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2158,Z7314,Z2158,Z2158⟩,Z2976⟩,⟨⟨Z556,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z556,Z556⟩,⟨(R u93 Z1532 93),Z6284,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2290 u76 76),Z7702,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u84 84),Z5466,(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨(R u103 Z1808 103),Z6556,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u80 Z2479 80),Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3422,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z6612,Z1835,Z1835⟩,(R u49 Z2528 49)⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5869 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2021 103),Z6953,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2778⟩,⟨⟨(R u80 Z393 80),(R (R Z4741 u12 12) u76 76),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1436 u12 12),Z6126,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2197,Z7518,Z2197,Z2197⟩,Z3009⟩,⟨⟨(R u80 Z709 80),(R (R Z5014 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1591 93),Z6452,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z7824,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R (R Z5676 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1856,Z6658,Z1856,Z1856⟩,(R u49 Z2576 49)⟩,⟨⟨Z299,Z3762,Z299,Z299⟩,⟨Z1323,Z5990,Z1323,Z1323⟩,⟨(R (R Z2054 u39 39) u56 56),Z7088,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z452 65),Z4831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),Z6196,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z7537,Z2231,Z2231⟩,Z3035⟩,⟨⟨(R u80 Z812 80),(R (R Z5039 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1723,Z6486,Z1723,Z1723⟩,(R u109 Z2360 109),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u19 19),Z5768,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6756,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2628⟩,⟨⟨(R u103 Z341 103),Z3816,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z6022,Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z7206,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2942⟩,⟨⟨(R Z508 u76 76),(R (R Z4911 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1503 29),Z6248,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2266 u12 12),Z7559,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u64 Z3058 64)⟩,⟨⟨(R Z908 u17 17),(R (R Z5153 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1762 u97 97),Z6528,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u109 Z2412 109),Z3318⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3642,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1203,Z5804,Z1203,Z1203⟩,⟨Z1966,Z6848,Z1966,Z1966⟩,(R u113 Z2714 113)⟩,⟨⟨Z372,Z3852,Z372,Z372⟩,⟨Z1396,Z6072,Z1396,Z1396⟩,⟨Z2165,Z7501,Z2165,Z2165⟩,Z2984⟩,⟨⟨(R Z561 u76 76),(R (R Z4979 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1536 93),Z6356,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2294 u76 76),Z7713,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3081⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5477 u56 56) u120 120),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1819,Z6564,Z1819,Z1819⟩,(R u49 Z2492 49),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),(R (R Z5504 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1824,Z6582,Z1824,Z1824⟩,(R u113 Z2507 113)⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1212 20),Z5838,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1972,Z6866,Z1972,Z1972⟩,Z2753⟩,⟨⟨(R u80 Z381 80),Z3857,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u83 Z1406 83),Z6082,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2177,Z7506,Z2177,Z2177⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z6368,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z7735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5621 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1845,Z6624,Z1845,Z1845⟩,(R u113 Z2549 113)⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨(R u29 Z1261 29),Z5958,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2027 103),Z6987,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2783 u120 120)⟩,⟨⟨Z398,(R (R Z4748 u12 12) u76 76),Z398,Z398⟩,⟨(R (R Z1460 u76 76) u84 84),Z6150,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2212,Z7524,Z2212,Z2212⟩,Z3023⟩,⟨⟨Z722,(R (R Z5019 u12 12) u76 76),Z722,Z722⟩,⟨Z1606,Z6462,Z1606,Z1606⟩,(R u45 Z2332 45),(R u64 Z3169 64)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z1137,Z5715,Z1137,Z1137⟩,⟨Z1861,Z6674,Z1861,Z1861⟩,(R u49 Z2589 49)⟩,⟨⟨Z317,Z3773,Z317,Z317⟩,⟨Z1332,Z6000,Z1332,Z1332⟩,⟨(R u103 Z2061 103),Z7121,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u103 Z2833 103)⟩,⟨⟨Z469,Z4870,Z469,Z469⟩,⟨(R u93 Z1491 93),Z6212,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2239,Z7543,Z2239,Z2239⟩,Z3044⟩,⟨⟨(R u80 Z823 80),(R (R Z5046 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1735 u33 33),Z6500,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u109 Z2365 109),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3613,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1180 83),(R (R Z5779 u56 56) u120 120),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1936,Z6801,Z1936,Z1936⟩,(R Z2675 u120 120)⟩,⟨⟨Z347,Z3822,Z347,Z347⟩,⟨Z1358,Z6038,Z1358,Z1358⟩,⟨(R Z2133 u97 97),Z7266,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2967⟩,⟨⟨Z525,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z525,Z525⟩,⟨(R u29 Z1508 29),Z6262,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2271,Z7668,Z2271,Z2271⟩,(R u64 Z3063 64)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5273 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6542,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u109 (R u103 Z2423 103) 109),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1008 20),(R (R Z5547 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z6592,Z1828,Z1828⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z233 65),Z3674,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,(R (R Z5849 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1976,Z6918,Z1976,Z1976⟩,(R Z2757 u56 56)⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u20 Z1415 20),Z6092,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2183,Z7510,Z2183,Z2183⟩,Z2994⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z6378,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),Z7751,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z5640,Z1118,Z1118⟩,⟨Z1849,Z6636,Z1849,Z1849⟩,(R u113 Z2553 113)⟩,⟨⟨Z290,Z3730,Z290,Z290⟩,⟨(R u93 Z1292 93),Z5966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z7039,Z2041,Z2041⟩,Z2787⟩,⟨⟨(R u1 Z408 1),Z4804,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6160,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2220,Z7528,Z2220,Z2220⟩,Z3028⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1640 80),Z6470,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u45 Z2337 45),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1143,(R (R Z5743 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1865,Z6682,Z1865,Z1865⟩,(R u113 (R u83 Z2605 83) 113)⟩,⟨⟨(R Z325 u39 39),Z3795,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1344,Z6008,Z1344,Z1344⟩,⟨Z2069,Z7152,Z2069,Z2069⟩,Z2916⟩,⟨⟨(R Z482 u12 12),Z4893,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1495 93),Z6220,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2243,Z7548,Z2243,Z2243⟩,Z3051⟩,⟨⟨(R u80 Z827 80),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1750,Z6510,Z1750,Z1750⟩,(R u45 Z2386 45),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3620,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u83 Z1187 83),(R (R Z5785 u56 56) u120 120),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1947,Z6829,Z1947,Z1947⟩,(R (R Z2679 u84 84) u120 120)⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨(R Z1381 u19 19),Z6058,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2152,Z7311,Z2152,Z2152⟩,Z2972⟩,⟨⟨(R Z537 u12 12),(R (R Z4957 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1528 93),Z6274,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,Z7692,Z2279,Z2279⟩,Z3067⟩,⟨⟨(R u83 Z979 83),Z5436,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u103 Z1796 103),Z6550,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2457 u16 16),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6606,Z1832,Z1832⟩,(R u49 Z2524 49)⟩,⟨⟨Z261,Z3691,Z261,Z261⟩,⟨(R Z1248 u84 84),(R (R Z5863 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2013 103),Z6950,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2769⟩,⟨⟨(R u80 Z390 80),(R (R Z4734 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u20 Z1422 20),Z6114,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2187,Z7515,Z2187,Z2187⟩,Z2998⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z6394,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2323 109),Z7798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,Z5666,Z1124,Z1124⟩,⟨Z1853,Z6648,Z1853,Z1853⟩,(R u113 Z2557 113)⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨Z1307,Z5984,Z1307,Z1307⟩,⟨(R (R Z2051 u39 39) u56 56),Z7085,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),Z6190,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2224,Z7533,Z2224,Z2224⟩,Z3032⟩,⟨⟨(R u80 Z806 80),(R (R Z5036 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1649 80),Z6478,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u109 Z2357 109),Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,Z5754,Z1147,Z1147⟩,⟨Z1869,Z6696,Z1869,Z1869⟩,(R u113 Z2615 113)⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,⟨Z1348,Z6016,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z7174,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z505,(R (R Z4900 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1499 93),Z6238,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2248,Z7554,Z2248,Z2248⟩,Z3055⟩,⟨⟨(R u20 Z894 20),Z5109,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1759 u97 97),Z6518,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u109 Z2409 109),(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z180,Z3637,Z180,Z180⟩,⟨(R u83 Z1193 83),(R (R Z5798 u56 56) u120 120),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1961,Z6840,Z1961,Z1961⟩,(R u49 Z2687 49)⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨(R u83 Z1391 83),Z6066,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2159,Z7316,Z2159,Z2159⟩,Z2978⟩,⟨⟨Z557,(R (R Z4963 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1533 93),Z6286,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u76 76),Z7706,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u64 Z3071 64)⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R Z5469 u56 56) u120 120),(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨(R u103 Z1809 103),Z6558,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2482 u128 128),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z5610,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6614,Z1837,Z1837⟩,(R u49 Z2529 49)⟩,⟨⟨Z268,Z3710,Z268,Z268⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5870 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2022 103),Z6954,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2779⟩,⟨⟨(R u80 Z394 80),(R (R Z4742 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1440,Z6130,Z1440,Z1440⟩,⟨Z2198,Z7519,Z2198,Z2198⟩,Z3018⟩,⟨⟨(R u80 Z710 80),(R (R Z5015 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1592 93),Z6454,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2328 109),Z7825,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z5689 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1857,Z6660,Z1857,Z1857⟩,(R u49 Z2577 49)⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1327,Z5992,Z1327,Z1327⟩,⟨(R (R Z2055 u39 39) u56 56),Z7089,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z2828⟩,⟨⟨Z455,(R (R Z4855 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1487 93),Z6200,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z7539,Z2235,Z2235⟩,Z3037⟩,⟨⟨(R u80 Z813 80),(R (R Z5040 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1729,Z6488,Z1729,Z1729⟩,(R u109 Z2361 109),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3572,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1172,(R (R Z5770 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6761,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u20 Z2638 20)⟩,⟨⟨(R u103 Z342 103),Z3817,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,Z6024,Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z7207,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2946⟩,⟨⟨(R Z509 u76 76),(R (R Z4912 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),Z6250,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2267 u12 12),Z7562,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u64 Z3059 64)⟩,⟨⟨Z926,Z5158,Z926,Z926⟩,⟨(R Z1763 u97 97),Z6534,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u109 (R u103 Z2419 103) 109),Z3319⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3644,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1204,(R (R Z5807 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1967,Z6850,Z1967,Z1967⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z374 u16 16),Z3853,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u83 Z1400 83),Z6074,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2171,Z7502,Z2171,Z2171⟩,Z2985⟩,⟨⟨(R Z562 u76 76),(R (R Z4980 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨(R u45 Z2299 45),Z7715,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3082⟩,⟨⟨(R u20 Z1000 20),(R (R Z5490 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1820,Z6572,Z1820,Z1820⟩,(R u49 Z2496 49),Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27578 ok27578)
