import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s41321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662517) (lf 57349) (lf 57349)) (node (lf 15101075615) (lf 3252619) (lf 15101075615) (lf 15101075615)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457864) (lf 6789149498030877360148) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 79791760605864921497911300) (lf 136905775325369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 139647641436176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 131955623329876) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 107764488110136) (lf 1843297) (lf 1843297))) (node (node (lf 25840603766799) (lf 3260681) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1044942876092203076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 8781587035567761784900) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283269) (lf 3547567) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610133) (lf 6125057699778824273932) (lf 64327403610133) (lf 64327403610133)) (lf 132507057627309))) (node (node (node (lf 1409359877) (lf 66528440148023) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599102173188) (lf 85771570872336) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819226783) (lf 9150593961442522431532) (lf 12819226783) (lf 12819226783)) (node (lf 761931) (lf 127553416003606) (lf 761931) (lf 761931))) (node (node (lf 900812294115631236) (lf 134156258083004) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3020251147) (lf 92369580261406) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 843877) (lf 135253084520516) (lf 843877) (lf 843877))) (node (node (lf 783705509597364358) (lf 3326231) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 82472499068936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487820840) (lf 9003056057440805912656) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 118208171532435) (lf 3178833) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308769138242388008) (lf 109961632350236) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 134704470204565) (lf 7969822179145682452492) (lf 134704470204565) (lf 134704470204565)) (lf 1144046262788374758))) (node (node (node (lf 11074183301) (lf 140204310323415) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 139647641436176) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55531042021381) (lf 109963377180726) (lf 55531042021381) (lf 55531042021381)) (node (lf 999920077649821850) (lf 108862657576996) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 42333143965709) (lf 17114800353) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856010252) (lf 95668786282536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 747682760227078164) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 130856380121176) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3309861) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 118756383326216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132506789159081)) (node (node (lf 1302683) (lf 3375457) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 100066161770526) (lf 1007677) (lf 1007677)) (node (lf 119311441748119) (lf 7231862345302922264590) (lf 119311441748119) (lf 119311441748119)) (lf 16175194349))) (node (node (node (lf 10134560903) (lf 66528440164409) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981128999046) (lf 98965710602256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276964839556) (lf 8855355999663247949896) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14832738461) (lf 9076770951952484466724) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479126669) (lf 3195139) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 105564659515436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1486246156249423882) (lf 891803996086911014) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15369543845) (lf 8560262128882793775160) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1753174) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8855446076609772716176) (lf 7674737322161552801800) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1071986469458493610)) (node (node (lf 34636696838159) (lf 3309929) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 135249460641806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16443662515)))) (node (node (node (node (lf 155655) (lf 16712114357) (lf 155655) (lf 155655)) (node (lf 15101075601) (lf 3424633) (lf 15101075601) (lf 15101075601)) (node (lf 8523358271) (lf 7527082324569524437036) (lf 8523358271) (lf 8523358271)) (node (lf 119311441764553) (lf 135249863294996) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 92918464454791) (lf 136905641238745) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 95667980976156) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 139652339056726) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 127555697705016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961448981879765196810) (lf 3162383) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308920467) (lf 139649654702126) (lf 16308920467) (lf 16308920467)) (node (lf 114912724082829) (lf 1071965573368102982) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 9002983993249698086980) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087049461892) (lf 3260741) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 7822131141761518780444) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 7969732107153134878732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15906480301))) (node (node (node (lf 2483134469) (lf 113038991888536552793096246) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 95667175669776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 778267) (lf 135249997512726) (lf 778267) (lf 778267))) (node (node (lf 5033287691) (lf 14093884496544902398014) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 100066161770526) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 738675560435449868) (lf 57730333745161) (lf 57730333745161)) (node (lf 1594336947366314084) (lf 129755660517446) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1187857) (lf 3473693) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 7231862342004387381256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205353373736) (lf 9076843038133824847960) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 118209782210711) (lf 3539285) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 7822338307344378200092) (lf 106115288719529) (lf 106115288719529)) (node (lf 9002984002601856041108) (lf 8707836057283482812428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144046262788341934))) (node (node (node (lf 1105927) (lf 9372063017957968363734) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 9150287701274697891856) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565910847266820) (lf 9371864823832450269238) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510321693) (lf 129753378816036) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 17114603713) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 109962437656616) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 747682760361295894) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 134155988795496) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026940557) (lf 3227943) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 117661166649416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461164236816) (lf 134149546344456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8855486620552901755048)) (node (node (lf 10478164980977407000588) (lf 3490145) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 109961766567966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415303) (lf 9076536752677232869390) (lf 135804250415303) (lf 135804250415303)) (lf 16175194321))) (node (node (node (lf 11208351879) (lf 66527500640313) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 7527172381168909221904) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229558448218118) (lf 7896161336625625464904) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8523620447) (lf 108862791794726) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015105872015) (lf 116559775957036) (lf 105015105872015) (lf 105015105872015)) (node (lf 128656552321162) (lf 13154607172) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986815079) (lf 8781695115361749106744) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465157) (lf 3326265) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 2080894) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309199059) (lf 9002902895471056437256) (lf 16309199059) (lf 16309199059)) (lf 62129722466349)) (node (node (lf 10551960982613777399822) (lf 3211631) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 9076689875064563744782) (lf 53332287348821) (lf 53332287348821)) (lf 1108019665060905138)))) (node (node (node (node (lf 1138821) (lf 16443547829) (lf 1138821) (lf 1138821)) (node (lf 123158188507280) (lf 3416479) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341871) (lf 105564659515436) (lf 8523341871) (lf 8523341871)) (node (lf 123709622493385) (lf 7231862349700968775702) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110510650499205) (lf 16711884985) (lf 110510650499205) (lf 110510650499205)) (node (lf 828755251310133384) (lf 109961632350236) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 139654620758136) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401323098192) (lf 135252279214136) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 96216999387275) (lf 3457297) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 1474612) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510062301381) (lf 76974940848136) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 9002947965552190685254) (lf 1908841) (lf 1908841))) (node (node (lf 30238650327059) (lf 3211591) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023607) (lf 92369446043676) (lf 66524816023607) (lf 66524816023607)) (node (lf 117112149942421) (lf 107761535320076) (lf 117112149942421) (lf 117112149942421)) (lf 69826572574767))) (node (node (node (lf 4630814725) (lf 136905775538359) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 109960827043856) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 136351119769646) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 17114783967) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 1294366) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 118761215164496) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 3408159) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 109964048269376) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 6789149491433807593480) (lf 62127843418185) (lf 62127843418185)) (lf 136904835915945)) (node (node (lf 963870386419851410) (lf 3211609) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614280873) (lf 136349911810076) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232775720983) (lf 82472901722126) (lf 52232775720983) (lf 52232775720983)) (lf 62129856946257))) (node (node (node (lf 4764803079) (lf 9372063017957162926262) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 7822176171160722800656) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305045) (lf 7231952429390097743908) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787531) (lf 1974497) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 117659019165736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 1071941933532561430) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 134156391448686) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 7969822176946659196936) (lf 132506252353741) (lf 132506252353741)) (lf 1925227)) (node (node (lf 12684861589) (lf 3195235) (lf 12684861589) (lf 12684861589)) (node (lf 1548443) (lf 131951999451166) (lf 1548443) (lf 1548443)) (node (lf 118211661586583) (lf 107761669537806) (lf 118211661586583) (lf 118211661586583)) (lf 16175145169))) (node (node (node (lf 13356032135) (lf 13872496543862660726840) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 9150666034429723279432) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 129753513033766) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 136350985551916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132727140421) (lf 15570526312) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927751) (lf 9076897063737167347768) (lf 7449927751) (lf 7449927751))) (node (node (lf 10182981059645083369476) (lf 3522875) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 8781587002582412951560) (lf 16309182611) (lf 16309182611)) (lf 15906726093)) (node (node (lf 12819095695) (lf 3375473) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 109962437656616) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882121) (lf 9076734911060837531662) (lf 66526426882121) (lf 66526426882121)) (lf 66528305913909)))) (node (node (node (node (lf 1204363) (lf 2023543) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 3441023) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 131952938975276) (lf 12953575583) (lf 12953575583)) (node (lf 1117015867454570696) (lf 107762206408726) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 900799099506311300) (lf 1007731) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 117658213859356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 10402988040) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305041) (lf 127556503011396) (lf 15101305041) (lf 15101305041))) (node (node (lf 96217938911371) (lf 3277077) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 136351522422836) (lf 33538661720085) (lf 33538661720085)) (node (lf 130306155323533) (lf 6051198663690790535176) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642281) (lf 8707836094666878156880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044239291965458) (lf 3342663) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 66524279119913) (lf 7822203199355556839452) (lf 66524279119913) (lf 66524279119913)) (node (lf 134704738771093) (lf 127552744914956) (lf 134704738771093) (lf 134704738771093)) (lf 132507192058031))) (node (node (node (lf 13221568645) (lf 136905775308983) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 117657408552976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953559225) (lf 7527091336166825705524) (lf 12953559225) (lf 12953559225)) (node (lf 1826971) (lf 9002758795676143108132) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 2089201) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 131951999451166) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906183) (lf 10403037198) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 134154378182736) (lf 1876069) (lf 1876069))) (node (node (lf 1225023080250834952) (lf 3178789) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 101164197019656) (lf 62128917192777) (lf 62128917192777)) (lf 136904835899593)) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764072) (lf 92369580261406) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (lf 1657386792662171728))) (node (node (node (lf 2617434119) (lf 66528440393817) (lf 2617434119) (lf 2617434119)) (node (lf 127005875298439) (lf 9150359758868735950864) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276964864197) (lf 136352327729216) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832804045) (lf 8781532974780047196196) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 16175079617) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 139649252048936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 891802896575283236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 8707800052675719594040) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3522861) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 131955086458956) (lf 65424633258007) (lf 65424633258007)) (node (lf 1080987069898653896) (lf 7969876220142187741192) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 15906726059)) (node (node (lf 14832607389) (lf 3178857) (lf 14832607389) (lf 14832607389)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 127552879132686) (lf 135804116066455) (lf 135804116066455)) (lf 7986896979))) (node (node (node (lf 40133315338247) (lf 16712130793) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999369) (lf 9371864802941729341456) (lf 57728185999369) (lf 57728185999369)) (node (lf 117661167575174) (lf 139651667968076) (lf 117661167575174) (lf 117661167575174)) (node (lf 17114587351) (lf 7969822193439333613606) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 105564793733166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 16510050422) (lf 59929625468997) (lf 59929625468997)) (node (lf 6912794663) (lf 8707755023276515573828) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283283) (lf 3440961) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 136353804124246) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 78074720927756) (lf 64327135158341) (lf 64327135158341)) (lf 132507057823949)) (node (node (lf 12953313437) (lf 3277173) (lf 12953313437) (lf 12953313437)) (node (lf 1548469) (lf 7822338313941447966760) (lf 1548469) (lf 1548469)) (node (lf 66526963769417) (lf 90169885884436) (lf 66526963769417) (lf 66526963769417)) (lf 13724918087123332661300))))) (node (node (node (node (node (lf 90117) (lf 134706483601589) (lf 90117) (lf 90117)) (node (lf 12953297041) (lf 3277175) (lf 12953297041) (lf 12953297041)) (node (lf 4362592311) (lf 9150593959243499175976) (lf 4362592311) (lf 4362592311)) (node (lf 12691900407449987498056) (lf 108861583835156) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 9740205152082650513412) (lf 16712114409) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168335497) (lf 86871887822876) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 108863999754296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 25840603750407) (lf 3293449) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 936857584546742342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 9002947964452679057476) (lf 16577847527) (lf 16577847527))) (node (node (lf 810733704834072708) (lf 3178821) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 90169349013516) (lf 64327135043605) (lf 64327135043605)) (lf 15906676941))) (node (node (node (lf 2483101701) (lf 69826975260727) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 86871082516496) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 778323) (lf 129752439291926) (lf 778323) (lf 778323))) (node (node (lf 1138699) (lf 2089087) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 94568603549726) (lf 7181017131) (lf 7181017131)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 942181) (lf 114362497499206) (lf 942181) (lf 942181))) (node (node (lf 783713206245908618) (lf 3375389) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 1490998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 6125057697579801018376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807456308923179341512744) (lf 9076843033735778336848) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782145171) (lf 3211601) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 7822320292945868685340) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406084) (lf 7969876222341210996748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372026984762366017710))) (node (node (node (lf 13221666949) (lf 140204310323383) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 6715317483540607893520) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11953940565911115726917) (lf 8265042165009354391606) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1810525) (lf 114360215797796) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 17114800321) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 98967321215016) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 10403086356) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 135254426697816) (lf 7315693637) (lf 7315693637))) (node (node (lf 14026940559) (lf 3326245) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 112163608428616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 127552476479496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 136904835670185)) (node (node (lf 1269907) (lf 3408225) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 7822239229252087496734) (lf 516147) (lf 516147)) (node (lf 122610110881991) (lf 7305649321597894688782) (lf 122610110881991) (lf 122610110881991)) (lf 132507192107217))) (node (node (node (lf 11208302727) (lf 66528306077785) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531652230) (lf 7822230214356251344912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (node (lf 1810589) (lf 9076897052742051069988) (lf 1810589) (lf 1810589))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 109962706092076) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 936839992360697894) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 9002983986652628320312) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1835104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (lf 1941613)) (node (node (lf 52228882882575) (lf 3342697) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575925) (lf 7822203205952626606120) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061472918) (lf 7674674275065304383502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880275)))) (node (node (node (node (lf 155659) (lf 136905641205941) (lf 155659) (lf 155659)) (node (lf 105563720745104) (lf 3449251) (lf 105563720745104) (lf 105563720745104)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 136903762043093) (lf 7674674278363839266836) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 110510650499207) (lf 136905641238713) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160357) (lf 98966515908636) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 136354475212896) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961448981879765196806) (lf 3211535) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1089971177462849682) (lf 100067638165556) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130305886871749) (lf 972891879123910736) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 7969930297422576746566) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957683957892) (lf 3293509) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 9371657643955939688476) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974708232082422267924) (lf 9076536751577721241612) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8855504637150434525356))) (node (node (node (lf 4630618117) (lf 113039213253971785714155574) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 98965710602256) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 9150503890549486485550) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 104576584825608356753915930) (lf 7969930271034297679894) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9597722763) (lf 14093884496544365527102) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 738667312957390860) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 130855172161606) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 3490077) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 7969732104954111623176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404873) (lf 9076897081329353392216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782145159) (lf 3359063) (lf 118209782145159) (lf 118209782145159)) (node (lf 136901614297257) (lf 9150503880653881835548) (lf 136901614297257) (lf 136901614297257)) (node (lf 9003002017000365523092) (lf 6051198666989325418510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1144045712696983726))) (node (node (node (lf 1006706695) (lf 9372063017957968363702) (lf 1006706695) (lf 1006706695)) (node (lf 127005338443943) (lf 9371657637358869921808) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940565911115702276) (lf 116560447045686) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6241820749) (lf 130852890460196) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 2040049) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 112161460944936) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 10403102742) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 135255500439656) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940553) (lf 3260711) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 135249057988616) (lf 123709085556937) (lf 123709085556937)) (lf 9150634525732254580904)) (node (node (lf 10478164998020038606868) (lf 3514795) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 7822338308443889827870) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 91268994875406) (lf 119311441649815) (lf 119311441649815)) (lf 16175177961))) (node (node (node (lf 13355835527) (lf 13872496543863466164312) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 109960827043856) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858438) (lf 8265105225299742343240) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6510338079) (lf 114360350015526) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552966797) (lf 3293443) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 13288824902) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 9003056044246666379320) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 7969930263337716285448) (lf 14295916691) (lf 14295916691)) (lf 13429734148749317144652)) (node (node (lf 10671546511) (lf 3244399) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 100066832859176) (lf 4094074909) (lf 4094074909)) (node (lf 66526426882133) (lf 7969930266636251168782) (lf 66526426882133) (lf 66526426882133)) (lf 2007157)))) (node (node (node (node (lf 1204357) (lf 16443416757) (lf 1204357) (lf 1204357)) (node (lf 123158188490896) (lf 3359103) (lf 123158188490896) (lf 123158188490896)) (node (lf 8523341855) (lf 7822338316140471222316) (lf 8523341855) (lf 8523341855)) (node (lf 136903762026697) (lf 7305649325995941199894) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 110512261111941) (lf 136904835801273) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 112160655638556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 9150666047623862812768) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321425) (lf 108864805060676) (lf 15101321425) (lf 15101321425))) (node (node (lf 87420906365063) (lf 3490065) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 7674476113383164837896) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642343) (lf 8560262136579375169606) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136297) (lf 94568469331996) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510599237781) (lf 108861046964236) (lf 121510599237781) (lf 121510599237781)) (lf 13503521126143666995246))) (node (node (node (lf 9463472261) (lf 140204444672215) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 112159850332176) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 139649654702126) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 7231871364596804927524) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 17114718431) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 116558836432926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013063) (lf 698140415144149006) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 127557308317776) (lf 1990887) (lf 1990887))) (node (node (lf 10035389073414974177288) (lf 3440927) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 112163071557696) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 7231871349203642138632) (lf 62128917192781) (lf 62128917192781)) (lf 128108608430249)) (node (node (lf 963870385950048390) (lf 3277145) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864792845495992488) (lf 139648446742556) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254343) (lf 7305586271203111387150) (lf 65426915254343) (lf 65426915254343)) (lf 62129856913489))) (node (node (node (lf 1543626759) (lf 9372058511608756486326) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 8855193839290336739344) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305037) (lf 7969822192339821985828) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 1974465) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 123156577386536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769540) (lf 1107970730551590934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 135255903092846) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422740499) (lf 3326251) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 1671244) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556881) (lf 8560117987306438590472) (lf 123709085556881) (lf 123709085556881)) (lf 7449976939)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 136350046027806) (lf 1564851) (lf 1564851)) (node (lf 135804653068487) (lf 108861181181966) (lf 135804653068487) (lf 135804653068487)) (lf 1085498367919587536))) (node (node (node (lf 7305658333200028598407) (lf 16712130805) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 7822338300747308433424) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007083520135) (lf 116561923440716) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101321431) (lf 134151559610406) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071952929991475342) (lf 139649520484396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 15838961772) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 7674737355146901635140) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182981059645553156100) (lf 3350935) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 139652204838996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089988771796639890) (lf 9002947931467330224136) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 15906726061)) (node (node (lf 14966579343) (lf 3457393) (lf 14966579343) (lf 14966579343)) (node (lf 1581245) (lf 8265042157312772997160) (lf 1581245) (lf 1581245)) (node (lf 53332287332425) (lf 9076770939857856561166) (lf 53332287332425) (lf 53332287332425)) (lf 13724918087124272316500)))) (node (node (node (node (lf 80273610948740) (lf 66528440377399) (lf 80273610948740) (lf 80273610948740)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 136350985551916) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454554312) (lf 108861718052886) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 7379454313395251101828) (lf 2007277) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 131951865233436) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 9127813128) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101272273) (lf 129755526299716) (lf 15101272273) (lf 15101272273))) (node (node (lf 96217938911367) (lf 3293461) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 139650057355316) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 6124985639985762959368) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 9002983999846767853648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10256777044238822162438) (lf 3195211) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023593) (lf 7822230220953321111580) (lf 66524816023593) (lf 66524816023593)) (node (lf 134705007206597) (lf 130851279847436) (lf 134705007206597) (lf 134705007206597)) (lf 140203907735727))) (node (node (node (lf 10000375941) (lf 140204310421719) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 123154966773776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1581241) (lf 100067638165556) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 9076545771971115532324) (lf 1728715) (lf 1728715))) (node (node (lf 42332338626571) (lf 2089185) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068532865973856059428) (lf 136350046027806) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125705) (lf 891797947900542990) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 135253889826896) (lf 7315726437) (lf 7315726437))) (node (node (lf 79724190736521) (lf 3195173) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 107761266884616) (lf 53331750363153) (lf 53331750363153)) (lf 136904835899561)) (node (node (lf 237595) (lf 3490139) (lf 237595) (lf 237595)) (node (lf 516157) (lf 9371702681051725103134) (lf 516157) (lf 516157)) (node (lf 103366625961301253300994070) (lf 6125057700878335901710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1657386792662138960))) (node (node (node (lf 4764917767) (lf 66528440393785) (lf 4764917767) (lf 4764917767)) (node (lf 819750800968704134) (lf 95667175669776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954875284611965060) (lf 139650862661696) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810645) (lf 9002893903664964468772) (lf 1810645) (lf 1810645))) (node (node (lf 95117487743109) (lf 1144050660901912768) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 972867689868099620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 8781587028970692018232) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3359023) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 136353133035596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 8560172030501967134728) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16040943819)) (node (node (lf 121506572181645) (lf 3211625) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 9371909846634584522782) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571270) (lf 129751902421006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986896947))) (node (node (node (lf 40134926016521) (lf 16712130745) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440740) (lf 116557896908816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 126457260597382) (lf 9150539935839179931724) (lf 126457260597382) (lf 126457260597382)) (node (lf 14967038111) (lf 8560118003799113007142) (lf 14967038111) (lf 14967038111))) (node (node (lf 17043571204107) (lf 3178761) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 891820488761327684) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 9002902928456405270596) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3473729) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (lf 132507057823917)) (node (node (lf 15100797085) (lf 3309941) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 131952670539816) (lf 12684992669) (lf 12684992669)) (node (lf 103972048137830297584173128) (lf 6789140490831622602772) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16712114419))))) (node (node (node (node (node (lf 155653) (lf 16712114405) (lf 155653) (lf 155653)) (node (lf 15100780689) (lf 3309943) (lf 15100780689) (lf 15100780689)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 12691900407449987481672) (lf 114359142055956) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 9740205152083120300038) (lf 16712114393) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128105521160359) (lf 92369446043676) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 139652204838996) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332555800657) (lf 114361557975096) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9961376916589078724614) (lf 3326217) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 972886381565771846) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 8560262135479863541828) (lf 16040911047) (lf 16040911047))) (node (node (lf 954848892909928580) (lf 3195205) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 6789140486433576091660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 15906676909))) (node (node (node (lf 4630585349) (lf 69826975031351) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 92368640737296) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 9371810776238875213870) (lf 17114325151) (lf 17114325151)) (node (lf 778315) (lf 130851950936086) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 14093884496544902529118) (lf 1006739467) (lf 1006739467)) (node (lf 10994736874783114616842) (lf 95668115193886) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933703852041) (lf 698139315498287116) (lf 48933703852041) (lf 48933703852041)) (node (lf 942183) (lf 118760544075846) (lf 942183) (lf 942183))) (node (node (lf 783713206245908614) (lf 3391773) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 90169080578056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 9003083079038570184784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 100615985488007) (lf 3244369) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 8855337961075482624028) (lf 101717107974313) (lf 101717107974313)) (node (lf 8117540287063797563540) (lf 7969930265536739541004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1080995317913796782))) (node (node (node (lf 13221798021) (lf 140204310192311) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 7526974222785304559632) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953868503918762827780) (lf 8855337975369133785142) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6510321749) (lf 118758262374436) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888517) (lf 17114734817) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 882790749048438804) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 129757942218856) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940489) (lf 3162407) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 1638472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 129751499767816) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9150666052579048063176)) (node (node (lf 1269899) (lf 3440993) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 7896026205547059920926) (lf 516139) (lf 516139)) (node (lf 135804653084887) (lf 7969732108252646506510) (lf 135804653084887) (lf 135804653084887)) (lf 16175194345))) (node (node (node (lf 13355786375) (lf 66528306077753) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 7896026197850478526480) (lf 1384489) (lf 1384489)) (node (lf 1468229559387750471) (lf 131954818023496) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 3227907) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 112161729380396) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 972868789379727398) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 9076770962947600744504) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3424567) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 1966192) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (lf 62129722712141)) (node (node (lf 10551960965571011592206) (lf 3195245) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 7527082322370501181480) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 7969822180245194080270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577880243)))) (node (node (node (node (lf 1161938600137375748) (lf 136905641074869) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 123155906789520) (lf 3187075) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341879) (lf 100067101294636) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509769) (lf 6125057705276382412822) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261111943) (lf 16712016089) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447385737) (lf 100066027552796) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 136355548954736) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401457348688) (lf 130854232637496) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961448981879698046982) (lf 3244303) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 1044949473161969744) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 8560226107782356140102) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087519248516) (lf 3342661) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136309) (lf 6346436651858344083484) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726248130400518164) (lf 91268860657676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1957999))) (node (node (node (lf 2483200005) (lf 140204444672243) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 8560262110191096102934) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 115457101795695841518534718) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 109961766567966) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 10403020812) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 134153707094086) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3522845) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 136351656640566) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 132506789404841) (lf 9076897090125446414440) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 819742003734659206) (lf 3424599) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 9371864809538799108124) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002018649834291348) (lf 81373390077966) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1974385))) (node (node (node (lf 1543577607) (lf 9372063017957968232630) (lf 1543577607) (lf 1543577607)) (node (lf 100616656707719) (lf 6715371526736136437776) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 134151425392676) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720907) (lf 2040033) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 1376296) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 891797948437413910) (lf 119311039013001) (lf 119311039013001)) (node (lf 107598678076773038304034852) (lf 130857722298476) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 936828446616682632) (lf 3309863) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 7231952413996934955016) (lf 132505178579145) (lf 132505178579145)) (lf 9150666052579047833768)) (node (node (lf 10478164998020038606860) (lf 3539297) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 9150503881753393463326) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 7674593210272011567118) (lf 135804250415255) (lf 135804250415255)) (lf 132507057856721))) (node (node (node (lf 11208417415) (lf 13872496543863466164280) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 7896107262643771342864) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468229559387742214) (lf 8855446071655795523656) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8523604055) (lf 118758396592166) (lf 8523604055) (lf 8523604055))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 13959913552) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274535) (lf 9076843020541638803512) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182981046450943836164) (lf 3391803) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 8560226073697495678984) (lf 16309215443) (lf 16309215443)) (lf 16175177963)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 8264961092519480180776) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 8560226076996030562318) (lf 53332287348809) (lf 53332287348809)) (lf 66528306159669)))) (node (node (node (node (lf 1138823) (lf 134705544077493) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 9150503889449974857772) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905638600) (lf 91269531746326) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110512261177481) (lf 9187586568371679461560) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 1277980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 1269883) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843423) (lf 114362363281476) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387271) (lf 3522833) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 117659824472116) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 9002983994349209714758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10256632915856606773254) (lf 3260743) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953542185) (lf 9150359765465805717532) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771141) (lf 114358605185036) (lf 134704738771141) (lf 134704738771141)) (lf 13503584176538450182190))) (node (node (node (lf 10000343173) (lf 136905775440087) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631073957) (lf 1179664) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 175926223011896) (lf 9150539919346505515054) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827027) (lf 7969741127546529169444) (lf 1827027) (lf 1827027))) (node (node (lf 13624500363) (lf 1148553160883421374) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 738675560569667598) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 129756331606096) (lf 1990891) (lf 1990891))) (node (node (lf 1225023080250851340) (lf 3473695) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973625493) (lf 1572928) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 7969741112153366380552) (lf 53331750395921) (lf 53331750395921)) (lf 132506789388489)) (node (node (lf 963870386419851398) (lf 3293529) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1116998273120780468) (lf 9150548916650155622428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106488855) (lf 7674521152677973508110) (lf 48934106488855) (lf 48934106488855)) (lf 62129722695761))) (node (node (node (lf 2617368583) (lf 2039929) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 7527046280379342618640) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 8855337980866691924032) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843421) (lf 8560118002699601379364) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093899) (lf 1843393) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 131952670539816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7969930299079227113608) (lf 11007123492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 7969930289725995352120) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3391789) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 116561923440716) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579089) (lf 7305793433487435923464) (lf 132505178579089) (lf 132505178579089)) (lf 16040960235)) (node (node (lf 12684861581) (lf 3342691) (lf 12684861581) (lf 12684861581)) (node (lf 1564843) (lf 139648580960286) (lf 1564843) (lf 1564843)) (node (lf 122609976533143) (lf 114358739402766) (lf 122609976533143) (lf 122609976533143)) (lf 1990771))) (node (node (node (lf 1122313) (lf 136905775554793) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 8855355968876922372112) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023044231) (lf 131955086458956) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114603743) (lf 135251071254566) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 98967723868206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 15973179502) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 7969885260326791331908) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3375425) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 123159664394326) (lf 135801968418967) (lf 135801968418967)) (node (lf 1744981) (lf 9076734907762302648328) (lf 1744981) (lf 1744981)) (lf 130307900154029)) (node (node (lf 8191210140077751713934) (lf 3482023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 9150485872852442087464) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769429) (lf 82473304375316) (lf 66526963769429) (lf 66526963769429)) (lf 13724918087124272185396)))) (node (node (node (node (lf 1089541) (lf 69827109511255) (lf 1089541) (lf 1089541)) (node (lf 55528357404677) (lf 3506559) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819292319) (lf 139649520484396) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 114359276273686) (lf 778333) (lf 778333))) (node (node (lf 900812293645844612) (lf 1941725) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 936833943771676680) (lf 57730333745221) (lf 57730333745221)) (node (lf 1843417) (lf 130855037943876) (lf 1843417) (lf 1843417))) (node (node (lf 6420178585566483398790) (lf 3162391) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121509793800333) (lf 81372987424776) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500509225) (lf 9076770976141740277840) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10256777044239291965446) (lf 3391821) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11511308765289750364200) (lf 100066027552796) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510330671253) (lf 135249326424076) (lf 121510330671253) (lf 121510330671253)) (lf 140203773485231))) (node (node (node (lf 11074117765) (lf 140204310421687) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 136351522422836) (lf 1613893) (lf 1613893)) (node (lf 1728667) (lf 101166076067876) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 2089153) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532857727317475340) (lf 139648580960286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 972862741193359374) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 127557845188696) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956877) (lf 3227941) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 131954281152576) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843385361) (lf 108860778528776) (lf 62127843385361) (lf 62127843385361)) (lf 128108474212521)) (node (node (lf 253979) (lf 3539291) (lf 253979) (lf 253979)) (node (lf 499755) (lf 9371720695450234617886) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 90169483231246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1657386792527921232))) (node (node (node (lf 4765048839) (lf 66528440295513) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531660455) (lf 7822203192758487072784) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1026932878649892996) (lf 112163608428616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14832803997) (lf 9076680879959936892964) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3162371) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 11141341222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 9002947957855609290808) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3457327) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 139651667968076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898653840) (lf 8707745983091911983112) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16040943787)) (node (node (lf 8117414155484147122316) (lf 3228009) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 9150666011339979096094) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 130851414065166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577896691))) (node (node (node (lf 9740061023700435124228) (lf 136905775456473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 131951059927056) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789254) (lf 9150548943038434689100) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114587295) (lf 7969930279830390702118) (lf 17114587295) (lf 17114587295))) (node (node (lf 25839664226315) (lf 3211529) (lf 25839664226315) (lf 25839664226315)) (node (lf 3691421747) (lf 112161863598126) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 936856485035114564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 7969930296323065118788) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 3506497) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610181) (lf 6051207673089068548108) (lf 64327403610181) (lf 64327403610181)) (lf 16175177933)) (node (node (lf 12953313425) (lf 3162487) (lf 12953313425) (lf 12953313425)) (node (lf 1548461) (lf 136350717116456) (lf 1548461) (lf 1548461)) (node (lf 12691792317210438565960) (lf 9076536755975767752724) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 136905641320629))))) (node (node (node (node (node (lf 90119) (lf 16712114389) (lf 90119) (lf 90119)) (node (lf 15101075613) (lf 3342711) (lf 15101075613) (lf 15101075613)) (node (lf 4362592287) (lf 7822203208151649861676) (lf 4362592287) (lf 4362592287)) (node (lf 123709622509781) (lf 118757188632596) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9740205152083120300036) (lf 16712114361) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128104447402121) (lf 94568469331996) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600517712) (lf 118759604551736) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961448974183116652550) (lf 3244301) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 136351119769646) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 1044943975603830854) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 8707836088069808390212) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087519248530) (lf 3227973) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 86871887822876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 7231862344203410636812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 130307497500845))) (node (node (node (lf 1409392645) (lf 113039213253971786519461942) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 94567664025616) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588483047582) (lf 109962840309806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1007711) (lf 134150485868566) (lf 1007711) (lf 1007711))) (node (node (lf 2885804043) (lf 14093884496544902529086) (lf 2885804043) (lf 2885804043)) (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 738667307118845964) (lf 57729796874249) (lf 57729796874249)) (node (lf 942187) (lf 127556637229126) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3440925) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 6789140484234552836104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487591464) (lf 9003056061838852423768) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118208171532423) (lf 3391829) (lf 118208171532423) (lf 118208171532423)) (node (lf 136901614297269) (lf 112160655638556) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002018649834406036) (lf 8560226075896518934540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144046262788374702))) (node (node (node (lf 7231862348606289805445) (lf 135805189939383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512800755716) (lf 112162400469046) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510321741) (lf 127554355527716) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932933) (lf 17114734785) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 105564391079976) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 1044920335634071572) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 130857453863016) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 3211559) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 116561655005256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078722576) (lf 130851011411976) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 105563719991326) (lf 417835) (lf 417835)) (node (lf 122610110881943) (lf 9002749776382260445198) (lf 122610110881943) (lf 122610110881943)) (lf 132507192074449))) (node (node (node (lf 10134610055) (lf 66528305946681) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762355195910) (lf 139651399532616) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6510338135) (lf 107763280150566) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 3260675) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 1409068) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 12349300792) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 8707908139066776682552) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 2031736) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150867) (lf 8707754990291166740488) (lf 14430150867) (lf 14430150867)) (lf 62129722662989)) (node (node (lf 10551960982613777399830) (lf 3162479) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 7822230227550390878248) (lf 4362575901) (lf 4362575901)) (node (lf 1777753) (lf 7969885230639977381902) (lf 1777753) (lf 1777753)) (lf 16309182643)))) (node (node (node (node (lf 1106053) (lf 16443547861) (lf 1106053) (lf 1106053)) (node (lf 123158188507292) (lf 3219847) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 136903762043081) (lf 90170020102166) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 92918464454789) (lf 16712016057) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 105563585773596) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 139654083887216) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457315920) (lf 134152767569976) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 87420906365067) (lf 3408145) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579221) (lf 112162266251316) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886871693) (lf 1044953871208480856) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 8781587036667273412678) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 7527028272577902870556) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319301) (lf 101164465455116) (lf 134704470319301) (lf 134704470319301)) (lf 69826572574827))) (node (node (node (lf 4630683653) (lf 136905775538391) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 91270471270436) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 17114783983) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 828747552983023628) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 135253218738246) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 3359007) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 139650191573046) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 91268592222216) (lf 53331750395977) (lf 53331750395977)) (lf 136904835915977)) (node (node (lf 963857191810515078) (lf 3178841) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184565) (lf 131951865233436) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 6051207674188580175886) (lf 1761367) (lf 1761367)) (lf 62129856946281))) (node (node (node (lf 2617319431) (lf 9150697582724241866934) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 92368640737296) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 136351656640566) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 135250937036836) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743115) (lf 2040001) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 116559507521576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 972862741730230294) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 135255768875116) (lf 15906709733) (lf 15906709733))) (node (node (lf 1204243) (lf 3326247) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 7674674271766769500168) (lf 114912724066449) (lf 114912724066449)) (lf 9150666052578913616040)) (node (node (lf 10537312397) (lf 3162467) (lf 10537312397) (lf 10537312397)) (node (lf 1548459) (lf 117658348077086) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 101164599672846) (lf 135804116164807) (lf 135804116164807)) (lf 16175177937))) (node (node (node (lf 13355901063) (lf 13872496543863466033208) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 8855337954478412857360) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 127554489745446) (lf 6376054815) (lf 6376054815))) (node (node (lf 7526974222789667537028) (lf 3350935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 855780147877691534) (lf 131952938975276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 42336231399437) (lf 14496784472) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986864231) (lf 8781713129760258621496) (lf 7986864231) (lf 7986864231))) (node (node (lf 10182981059645553156114) (lf 3506491) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669463) (lf 131955623329876) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 8707800026287440527368) (lf 14430134419) (lf 14430134419)) (lf 132507057873101)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 7527172394363048755240) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769431) (lf 9002947934765865107470) (lf 66526963769431) (lf 66526963769431)) (lf 66528306044981)))) (node (node (node (node (lf 1204359) (lf 9150688575524852891828) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454570708) (lf 101165136543766) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 756683911430455428) (lf 1040507) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 116558702215196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 9127026696) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305049) (lf 118760409858116) (lf 15101305049) (lf 15101305049))) (node (node (lf 96217938927759) (lf 3195157) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864341) (lf 131953475846196) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510062301325) (lf 7674485120582419595272) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642313) (lf 8560262142076933308496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10256777031044682629126) (lf 3293511) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524816023605) (lf 95667980976156) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307415701) (lf 118756651761676) (lf 119311307415701) (lf 119311307415701)) (lf 132507192090799))) (node (node (node (lf 11074084997) (lf 136905775440055) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 116557896908816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581247) (lf 9150593962542034059310) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 8560036937906308562980) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 2089209) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 123155906297886) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 747682759824424974) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056612319460) (lf 130855843250256) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1225023080250851336) (lf 3490079) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 8560036922513145774088) (lf 62127843418129) (lf 62127843418129)) (lf 132506789388457)) (node (node (lf 7896026205551422750854) (lf 3342681) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1116998273120780456) (lf 7379454321087469649950) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 65426915254295) (lf 7969669057857863204878) (lf 65426915254295) (lf 65426915254295)) (lf 13577312605488510992464))) (node (node (node (lf 4764852231) (lf 66528440393833) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 7822194185559232315408) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101304989) (lf 7969876235535350530084) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835723) (lf 16712081633) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 136350717116456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 882795697320525860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 8560226100085774745656) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3457325) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 117661435084876) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (lf 15906726091)) (node (node (lf 14832345229) (lf 3539301) (lf 14832345229) (lf 14832345229)) (node (lf 1564827) (lf 9150539910550412492830) (lf 1564827) (lf 1564827)) (node (lf 135804653068439) (lf 118756785979406) (lf 135804653068439) (lf 135804653068439)) (lf 7986913395))) (node (node (node (lf 22541129293831) (lf 136905775554745) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112224777) (lf 9150503874056812068880) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200129735) (lf 136353133035596) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101321375) (lf 7231952430489609371686) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664227982) (lf 100067235512366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 16375832692) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8560181070686570725444) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3408193) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610195) (lf 8560262102494514708488) (lf 64327403610195) (lf 64327403610195)) (lf 16175177957)) (node (node (lf 10671595665) (lf 3195253) (lf 10671595665) (lf 10671595665)) (node (lf 12685058205) (lf 9371846801737359360040) (lf 12685058205) (lf 12685058205)) (node (lf 66526426865737) (lf 6125057704176870785044) (lf 66526426865737) (lf 66526426865737)) (lf 112434528969722038816768052)))) (node (node (node (node (lf 872488965) (lf 69827109511223) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662084) (lf 3539327) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17114325175) (lf 9150539918246993887276) (lf 17114325175) (lf 17114325175)) (node (lf 761939) (lf 118757322850326) (lf 761939) (lf 761939))) (node (node (lf 900812294115631238) (lf 1941693) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3154485291) (lf 139648446742556) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 972862740790706184) (lf 48933166948361) (lf 48933166948361)) (node (lf 1843409) (lf 134153572876356) (lf 1843409) (lf 1843409))) (node (node (lf 711647915559436422) (lf 3277079) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 109963377180726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886822541) (lf 6789068426640514777096) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487820872) (lf 8781695128555888640080) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 100615985488019) (lf 3539277) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511308769138242404392) (lf 9371765730346996776988) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134705007206549) (lf 7674674273965792755724) (lf 134705007206549) (lf 134705007206549)) (lf 140203773452463))) (node (node (node (lf 13221601413) (lf 135805995245751) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 136349106503696) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663131) (lf 107763145932836) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 17114800369) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 94569274638376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013061) (lf 738675560972320788) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 129756868477016) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956873) (lf 3260709) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460757) (lf 136352327729216) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192721) (lf 114358336749576) (lf 62128917192721) (lf 62128917192721)) (lf 136905372803241)) (node (node (lf 1286299) (lf 3318163) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 9371729702649489375262) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 6789140487533087719438) (lf 119311441748167) (lf 119311441748167)) (lf 132507192107241))) (node (node (node (lf 9597689991) (lf 66528440295481) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583082487942) (lf 7527082309176361648144) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026937276696404100) (lf 7822338331533634011208) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1810637) (lf 8781623046772594769956) (lf 1810637) (lf 1810637))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852390) (lf 100067101294636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 882796796832153638) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 9076734934150581715000) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 3506479) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 1736788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898621072) (lf 9002893888271801679880) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 15772246187)) (node (node (lf 1302559) (lf 3260777) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 9371720700947792756776) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061571222) (lf 134149948997646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443662547))) (node (node (node (lf 9740205138888510980100) (lf 136905775456441) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92919941079177) (lf 136349106503696) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121478) (lf 9150666036628746534988) (lf 126458200121478) (lf 126458200121478)) (node (lf 1144037465621446814) (lf 9002947947960004640806) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 17043571204103) (lf 3227913) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282405043) (lf 1425454) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 972885282054144068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 8560226106682844512324) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 82472767504396) (lf 48933972254741) (lf 48933972254741)) (lf 16175177901)) (node (node (lf 15100797073) (lf 3211639) (lf 15100797073) (lf 15100797073)) (node (lf 1548445) (lf 139649252048936) (lf 1548445) (lf 1548445)) (node (lf 12691900407449987498068) (lf 91269397528596) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16443662549))))))
set_option maxRecDepth 524288 in
private def p41321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62e0ec804d00f2387c2d78fd11bea012c6d8804902520bb409080b10032004409281f303e2332c03a829b031607447e9837307bd062e70f85af19963dfc1b9884507be1e9c19d87c30316388c2ba84fb1f053f4e1c085df05fe3ee62b381889eff0e042ef82ff0ace062a4a1c5c908f901de38681d9025201340278051009601246d88fb51fba11fc25984ab1c4216bc70f8e191efe3e84092812104be02c403b891990d2217470b836d1c5101de0ec804d00f201dc71089191bea012c6d881f11996250c707827d1fa53dfe0ec804d009636c403b807905c60ba47bf886910ba385c714836d08763ee27bfc6e719963dfc6ff89431fa213ec2be8e0f1bea388c713804106821b5c11c823b048e0b2c1ef869982ae3f322cdc58f0b3619020ecc04f00a2076473481d900a2012c34c8dd29fef1c041304699809204a403b86989fc30dec7f04de181620b8c08e46999fc637847cc41d98262013c0ec86991cd53f7e0f581af1fab006408f469983b2013c02586991b9537fe0008fd48d330764094804f009207ac7ee8f7b1fbe047c7e58019035e17542ec85d10c8239b47378e7510ba01240f58129023e00640d785af03b201e4027804b0d3208340e98dff1fa23fda801c30707bd400632c85269ff712d47fac6ff08f93c8e17f837e9dbf010c0c44bab97563b5476b885d1dbd2eae5d58f1710c23c8a5d5c86910be3c724d9c5cb08fd23a61fc83fd0475180647489b30c010766098804b03b237540948fe300ee2eac6f0c24715992eae0ec8131009601247fa4b9588662eac0618b949bbf05540d941d98252012c02481d91972377c7fd8dd09bbf012c0ec870d00ee01e4024847b08fe17646ef8de083b31c34094804b009207ac7f18fcb1f8a11fc17182e90baa174432086991f320dc40ec820c9fff011400d4ffd8ace19027fdc4ab08f611e435586b10baa17447fd86410a0a13a4008845c9ff71a64288855a9ff312bc7ed4ff79cce33746e584ab03d6047c7e5847b08f2004435585d50ba2117422f86590c813fd60948f991ba93fce15382ce922f283c48b4ff191da27ea7f7cfe513b53fb6370804508b93fae4df898a9fd307ac0d6801902393f9e42f8f7e9fa315fc00480011fa13f96507893a9fc707ac0914fe18fba213a0ecc1d907bd3f7e2e584b308f13f7625a8fdb8dfe11ea7ecc5cb096611f27dcc43d026201dc03c8129009a013c028804b00ea01247e28fb91c3a386c70a8db11f6a0bb417182e9096612d47d58e251c3e388448c8df51fa609f4707894310aa218c1da83391c4d3f4e0268e2100ea385c14d8fd3008215d42be8e2706821b7c11d8189031a0fec7ebc15707bd246635f8009000215fc7e984491c2e26244c5827d11d223b47078919128205b405f821e9f7304c403b80790252013c028804b00923e646e98dcb0e1a11ec23f85d91bc237546efc001096612d46eb8dd90d7e1ba47dc885d01861c944ed88e31276261410f84491b7a15d42bf857d1b5a377c0aa8fbd80820d040c44f9983d63ef24a1c6e70d7e00047cc87250186278c10f88ef91de250a05bc1c5016d3f4e00086bf0dce21a47e94fd58d7e3f4e3928f7d08913f463008f831362283c060891702d93f3e4f689b29f9b1f841854fcb8166047a7e4c7051f8f1c341784fc59ef632e27e1c22500353eae13087010e1a1362497cfab125d3f063c682f491f323e44974fbf8db61e2a7dec11f003206b27ddc7550f413ee642e86e91efd3ede13187070e1622d27dace1b1c2a3ece386847a9f631c2c1304faf82b606b27d6c15503593eae50a89c09f5305f40bb801a9f4f0a9c17a4fa58cb216927d1c70d08fd3e8638682629f3f194c2a585229f3b0a9c3bf82d49f37159c2d549079402241a7ccc6e71efd3e5e4f689189f2b194c2914f93941e26127c8c70d04c126ae50a89aa9f1f244c4e149559422255247cc8f913821a324d6c8f113593e3655e8b4103f22a7a7c5c98b137e25027c4c65f0a513e1e1f88f649f0b1d8c3de4f83800211143008f81930a283c4d8492792c6282c4934f7f80021afc22387251efb261450789da9ef707040e2811e9ef31c647bbc2171c8d3dd64f887b89ee71c0c7b5884a9ee31c0c3d04f6f854e0bc27b6c6fd0e891d3e355884a8e9b1d34355874e9ed71acc35a87a09ed31aac35687a094271c0c42549f1942628544f849f38302115c2d648f391e627ca7b3c38707b20be27b2c2a705a93d8e27286409ec30ff43c488a09ebf019c08f4f5d91e6244409a492592ee244e508892491eb25f409a88f512253d6e11183f5059d3d664bb8961942225827abc5eb0aca16227aac5650b793d4e17f8f51854e0fd41ef4f4f8dba117a7a6c9391e9728344a247a99e6a0eea3d3c7a70d621ea2091c123002a04924e7ca1f12ff10b447bc8f712fd237e46f89cf0d513d264558a1b12bb27d44ae495b942a256a7a3c15500353d162b385a69e8706f4203843103d23d064ba8f3f942a24ba79eca1d126f272c49b4f3b942a284a79cc3f505a13cde2188f35942628544ba4c15880a29661f381bb086202fc4be81cd121f23d44954435837602fc0e68135124a28444874433886630540608a58886702fc0648a76877710d41dd84329e6706ec32483e703953cc60de866b080e079a348c4e30a411a3e348861d0d1d3cbe3b083dd0c81) (q (ReplayFast.packedGroup 6 0x44f63ee8848a277449489a492192e6248289cc6cf226f1d543df878aa26b1bc423451338d6a1e92898c101033944be1a890d0a25b00d404c512b8dfe12f423d50eb810a1f5c41490eb129d16b601a80968b5316a431785aca22301748885129924225cc4db512788d244960839123921a264a890c6ad0f49447e37e8746a23b18ec31b85daa237099488cc033028a025a88bc033028a026288ac701050e439e26490e6923b283448e511386a2090a87ec03f21f90cce1b783b6864f0ccc19383dea223432485f8084930b26142bf8a0f13621812887c1cf01dd44361a783b6a21705440cd508f839e082a34bc6ff211d164e34b85930c35423e25c908ea21307ac08f51078ad61902882c35b2136434485fd0bf132d440e0f59020a203261450788fd010543fe367803f095e43f628f845ca1f7013404150f98a3a143432050e38da6438a87bc5cf0c8143d6055812092871bf425c8942a04b073c01d80ee93cf40944f350f38f4220b435b50f180a243221b9c37306f20f7a877c7bf21b943b62578748a1d725cc50349d1941e27443544ff18d9e099486b498b804a15f485887f31fe2262a4feca0d13f943a637f84af21cf1b4c3a550e5904e01fa795c5a10672205a043c04f010b1bdc7954001810a000404350e3895e1d12870c36d04c1437e0128448a1bb1d543d250db8f7e1bec3d250d98f961d1286bc7cb0e8d40be45787a690570abc1ef4827a05e2612352c82b0d4a209a86ac0252161434e37b835b0485434637c824283171c040c550cf8df2090c235834f0b5e213a866c997217e0902865c1cf007603da864c6f50b6611aa4f1c9e3129d431e2cb8184a18b1a7430b50c39f262642860c8c9109942fe4df894ca17b18dc29050bb8d6a1e8a85cc6bb0e4942de2e385c10c8142d639284692167404c4ec50b18d8e15f422450af83d606c2856c8af109942ae425879d0d6d178e258901c8bc3178431a85e2a15301c47d950a78ace177a852c7dd0dba1ada851c57f089142861ad908693c725cc4f18720a13f11ac0cb9081132942762da8b48a1371bd484cc5b908d5425e0418903937e240a84ac06101390e16384806508f90e0e1c183d30709424e019813b20b94246368888b0e9525264a4890d94022432847c5cb08f94236009800f0359422e00781aea11340d404150878dda016412150858fba21dc42750838336252c840c9ed123d41fe035847a869b08a40c08349869a0f341a44f9180e23e422e4c5c908ed06d626086d30e8906c60da8017036141f61ca8d9aa0f7101c3358fe09b372c641cd8b0c9b3336646ca87b31b3541e62a586530a55255e4fa895692b326044ac50778dd61c9283ac6e1047541ce1bd836f052516462c88640a0e302ac0764369833e056c1a583b486cb0da41b283dea0df107421082629e431b8411d817502fe006c06a84609dbb106c1be4edb9dba3c8476d8f16a0db05540d7506b8d561ab43d14f219dba3b5a76dc8671e413b6676b8edb0f5e3b62834c5710c813d2617088971e91419e4b989e2805300a415b821e9dbb3b7478d88651da93b7643488631db941963ee904aa0c705540c4506182fe0d1a82fc0ab0239417605580f090a31f7440b484d909a1acc428505b9d6a3adc3d78eb2a0b3226c82950578e16098a82ac4171f4d414e75c8eb310c63ac2828c121055202ac16b504f8ca2194c2304971943e0f244c0897092cb282c4b2504d90422074597504b8e0622bc425504985a20b6415480eea08f02ac0775045838a06fc07750438ad21fa2820c1830b4d27de50789f6a04302ac08f4db1a0423aca48dc91b1b6140fe154801aa05301448144f2b86a6090a778c6f908d13b96778886510c63b92778cef110d23caa81ec05d08d527e649f89ed13f140ee17f83de9dc3216c42c8ee0a073010c0c250378e0e1ada81acf4b11f540ce141870700c6097a818c081127724ec817ca0f11f940b67a589d8a057404c4d0502988d2409e040898f931e409650688fa9fab005c7ea5023854e0bba527c53f149d408675c88571d75407e263901d8072117a80dc6b70fc6190280cc4c50e89405e37d8746a02b10142164a0987ce10ba478c8f11411404e506898ea02318cc31f8522a01f018404c500d8df61d12805c6bf0932111a3efc7df0c81402618986c1005a0882803c6bf093a1c92802c2a70162047207bc155030903ce079801101ed3f86310868a9fa7196422685229fa3203c3ff86b69f73225c40e88a4935b1a34310c4310a0727244e5897c89ff13fc31085028b7b196c40388a0831b16f44d68932830f061c009818c814300dc36f8337051208e204fc0a1001e027a471c019002e19ec08f48e1801a238c4704fb58eb613a2712c06f1c493e0e34688ab1eff3cec4e04e258bb21c2423f4e218bb23f826d8cebd1d122184765491b92363a1c42f8ec2923721a442e8e909233108c45a48ed8da611620ecc6d505021d220c5c36b050a0982092c6c1043d01de026805103b2386c0ec8131009a01dc70e407991da246a03bc1d9009a013c70a81d9009a013c028804b009201dc03c8db11f6a38947ee84b305da388470f89191f4101e603b870d03b201e4094804d009e014402580491b623ed47128fdd08fe12cc25582ed0b5e387c70c8fa104be04940908fd103e6004400c8df503160db41d28fb90bbd) (ReplayFast.packedGroup 6 0x38362408e0d10aa02341328e39069e377c7208e451bf23bc426389911c7e3e4c35f802f089215d48624e39890244147204e0d84ca21744318dff9c9e01547208e4d140645947254daf811a099424084bb096238346ff8daf1b8a21744318dc92352371a706ce0d1c6a21744318e3b235238e26ffce450dda015442e88631bfe1afc72d872313b627647c98f4b130247d41214e5b8f66392c72791651c9937fe7088e5d2352396a6d5c29304ca12046d58e2f0dda3904778901313b21c9485c86bd1b8339246ddc89b1c9936ae046809304ca120425d84b123ee36bc6dd8dc51b821bb435f917d1b5605546ef834f074a469c0c485751bfd47de1328e2f1c8a38fc37680550d7e45f48d391f5869e383c8f9cddf1bf147c60e78186a2cb1f744399164a3df194c2904909820e24242224e139c2638446be8057014a13d48e2d1c5020d47467238e3f23a2360a8f6c17902c147ae35e88650e4942ae01590aaa19b43345a251e98d8e11228f3c34f2209479672285b71c9d23964728106a2bb00e4369845ca19b457487590cca2bb47248ae50cd9c86472486651e38dfa21fc3a551e1911a1d328efc3512209477605780eea3b70c040b051d9850e018c04d51d78dfa21d489e51d5860a05827dccfb91c79239648688e4a3a718ec29151d1805642ac3759192a39f25bc4c34729850e1d22393c7290d421c9a8e6cd7d0b6a36228e5c5a11e9d47260328478a38f19f40fa51b989ca02da7b3c41b1ecd041602b91bf020a45ec380825f05b6042c485890d1f26264c23486a10dea39746c58d8189ea111a082c0571b0238cc8dc80a5020a4716485890d1f26264c8e1c44723831a8423451bf80ae3bc44c9890d020a46f60528d82a37704b46c151b99b0213d4719515da2ba390a8cfc5ef169146763758468a3171afc391515d9c821234723512fa056151a882cef1217e4342875c69d111a1862867c6cf0e894336720848b1c8942ae27a900aa13f1b6422e509d804e238283ec73b10fa22243f486b69fd33fa472240cd819a006a806cf69201940667b591649293041c4a482409fd316cc7274fb99c8e09bc7174f998e0e097a50ac75314293b86386847c94230174867436982aa0da2507c7032155283602d909e9317127c4c5443587da10d2505c03b2339280e37890cc8f271bc43c94a01892642724fac0671fd127ce0338f9893db01b48c549d7892245724eac35321d5274e02e91049397017489749c9885241f24dfc8571dc126f63368fb893731b4c80c49b58cb227ca0e5c1bb039507a60de81e8839b06ec0e641c9837607220f3c1bd03cd07960de81e4914f225c45348ad912e22b2454c8971151229644b88a49157225c4554981893a467a496c981125924564c0891492e7272c4e442a592e60a924b4c97312d124164b9890491d726fc47549a5937e26d24cbc9bf132d25464fa8950922327d448849639416258a4a9ca1112a5239e50888e6933b28444ce499b93da280a4b7ca011349138650784e091bb283446e46cd93ae1b32354c9d50d5125b64e986a88c5726f43154953937218aa270c99b09c10f264b783c891cf25b41e442a592a60a92006c8e700192396472800c91bb237400648eb91d600328dbc70508ed44d602b9134a36b018488c50d180ba4342878c49321e100a636280289de30174778500984ea40227ecc06f1fb1076638081d89bc301a46f04161838605820eec1bf03b907d60e081f4a2f701b48bd514b8e12452a0c5c06d03153e860388fa09ec3197c7b051b38a2a11728d8c3d907aa0dfa2cfc5670bb5074e0e9859f01ed24264848982a35f04fc7f1517d893a45f28d6c80711b546ae1419152a3531c241b79084a34f1bb4816824285b30cbc1ef42d385a60f3c16c5191896211ea4ddc62b079246444dd5173893a45ca8d2c039096202728d1c06508f546860528106a33f00bc8b9519d839e466e0c1801901d9466603291978e0a11ea8cac6e9205a42828c9d0c308d143f636c90fc9ea7106c7a9492b92560f248c8c9cb12dd462e0aa918aa31f0c340c4518d80c60a0c870494f92e6253a8b4c26f22d1462e1bd81b2a313055407b801b01c219848c3c4e50a4d461601580c3088d460e04b9181802204828b2c70322c945fe3aa86b6a2fb00bc8038f7d22e540b68168724a2f70dec7d84fdf80c204fc7ef517991c22642894d129033545de385825c8b931c242e445858b0a45d64e189a79422269a795c8771e5545ce35f90a2a2e30094041516f924a10aa8b6c70b06da42122cec7df0c8205742b945918b3a16428b5c2dd048145a63769112a2cf0fe41ef50cda26a0b748665165915e21228b1c12b01014586036837b20ad457e0e78182a2bb1af44319076a2b7008404151598b6a11aa8abc36d1f21455619c843b0771454e1b58f90a2a302bc320508780d611fa4a2ca0d128a421a795c7dd0dba3caa870c70b21c1453e3aa88af0f4126ce38689b2a29b01c47d15067a0ce241287bc5d321ed1a5e0378696a29701bc2ec847ca29319642d350eb84da013c37b885b21d53e0e3348f82a28f17cc5b851458f8a1d124f2ca0f13c92426506890893d728044f5508380a205441ad85b9210643428a1c035013928563c9894f12e627ba4b5ca1512d60f2248fc91f13da2402871c6ff21c545060a8857f005e05c289fc43b076d))) (q (ReplayFast.packedGroup 6 0x26544869081020e002c0cd410980ae029401581071c2624342da899308cd041602b871f13d6448c23340039212015c72180fd01520a1c03191190e0209841a7825f05b6433426484d10902062c8bd89530006362473080a50dea449a001c0571342000c83681df02120414486802b132643246c5400380ae151c6538cab1b0a35ec6c58793000646a22a3c057014a00ac0838547121a15fc4c990c91bf9268602b8d871cba029489290c892a703f4054828700c61c04130890900ae390c88c825f08360b6c86684c909a212044d08dc91346397c4a98d889b93018c01a815505ea2836156801a9347015c6c18df9005615fc2a349a180ae39646c38953a26a029489249098152433425e8e408e3f395c2da8e108153391c05480fd00c60a0c88c8e432376390c71c8057219a120405480fd00c60a0c88c871f098e474238fce4300ae120437584691326243403182832232463448480570dd611a480989d9132a266c4c9890d00c639145068fe91c9e360c38f80a50d46041c41482db069e096a484d0851b0640cc05282db020d151e05284f5121102a672190cd090203f40318e390a8e131c0548e468a8b00ac27a85448d4f1a2c4a989c28a8b15144d189a11f26404c8e140a980ae02a4353911b23a102a671f91d1223602a22a3ce3900ae390c23180fd00c6433424084d30072151c09491bb1c8e391450686eb08d226548098fcf13b2372472486d90a3e11842ba809704ca1c9c4eb853f1cb616cc2fd45479c8e38e423190cd09a6015c07e806309021bac2348993121a39142a38707213a02540a2825f05b646f4083509d81fa390c71c8057219a120437584692026276401c8063012e2834132872713ae396c2d98a388a8f390c02b90cd09021bac234899312de42142a3909d216b17bc5b0509d80ae1bac234901313b21c7c35e8e4d213a21cc5b3509d9fd22d82842c7b31c953e8e17f83429de31c2c12f4e63860e410a71ccef11c8127ae7088d8700a64682085c2af0d6d04260858007021121962db88288fb320745b0479390aa219c4308e630da21f143a346a79c8e38fc71e86eb10be21942348e5b202638e2341c5a108c102a637586bf2169000e341868500ae1bd486485b31322264c4ca8f93121a27ac4cd810b020e20a4352800301521a9c35187d90826111c4a98533142e1e4c4554ef181fa018c7d14e0d8eba37fe05682b2941b21a442e8e3d231a393a4c3cf7d0e3d03f607e8dbc928b2e042f78b7681fb38bc86680fd0992134424089871c863bc44cc894f132a42044c88f930df2015c4a2909d1c8a38fc70785b51c1a04a48dd8a0d1bfe00cc88c8df91c7a005400b81cf221e060c0c284eb067215d472686c7088538364c38e43219a12044a2909d1c1e03f42688e450b6a132471f8ef113223e4c842910d1c1a360a886c02b09ea47042fa8444a10b261c72190cd0902251484e8e0f01fa134472285b5099238fc8428e0d0b6a3bc44c88f931b0600ac858918b1c9942167078e3d06a22de45938879070538360a28a3881fb433424089871c863bc480989d91332253c4c88f930df2015c23189451c8e427470791691c7a46fc09491bb0066446400a8e0d1c8a42142638e3f0d7e47f442a871923be13ac88780ef1bf200bc0a8844911c215d407e8617048a081c88651bfa19a12044c38e431de226644a78e4700ae118c4a2909d1c1e45a471e901313b2264c4b789911f261be48df8e45210a131c71f91d10d7e00cc0a29119002a47f442a871923be151c2758681221e185c8f38df8a3fb1afc6e48e490d3a10ec44891fd0772084c30b817f1bf146fe8668481130e390c4a2909d1c1a383a84ecef11322015c03091b5237646fc6c181df014a41b40d78df9029e42728fec02f0892160c6dd49879c5e25148668e431c82120425d84bd00ca12c488c8e45237601947238e3f1b061bb485584f5130e25bc8fe885d10c6396c2a251fd9c8e42ac7c989db0d7e1c7c3d98dc31c9547ee340820ea3f33da480b51f78df61b3c3df8746a3eb1b3c3a34a0d8df201540a8802f11c203ec50651e78aea00bc22451df932625bc4c88f93088615042ba86810c2d4706778902b0a8537de2bf8df6a35300bc2bf8605136226bc7c99013238211228cac6d10dfa21d43a3518b91162de2898c41f07bd4446340820ca20b3f3c4ca4dc5a19216cc6e250c59ed6214a856c061012d38362da8b609bff0d4451c91310489372635d87b50e3d371e030906c9b8b26547e786029b871c1423f4dbf80b245a26d5c3390b4526164c28980928b43342408265011a25143a184d1097a1324399828f1b5638bc6ff8dbf1b8a370c43388611b8e37243ee91e7109d37fe7228e411c7a44444338dfe9b5738bc7208e451c7e38f488891df220a393c707834f0366213c0aa87dd1bf216a42bf8b70928b391c6de8e43219a0a4c6d58e0d128a38bc8668265210b014c24090ac928b120425d84b11c5e3914132885d10c6396c3768e3f1c9e39348c58709210a27641a789449c1b09942408e0d1b7a38bc02990ad9c82274c50191051c9e42b47254e0d84ca120425d84b11c1a36f2856c34f1b5d383671780530dda391471f86bf200e46548d389d91c9e0d3c7a5824105ba392c6d7c87b215936ae6de8e43219a0a4c6d58daf1c1e38347174e3b8bde28e271cc9d92315) (q (ReplayFast.packedGroup 6 0x465a991c04d00f94c862408000a63f06fc0e0814b263b1a6c106531b8da222243a25319a632340c2528d04a633123c2498d0aa62f07140e082ed024d4c562db8aeaa6271f5446f531186d64232987c66b25894c36026910aa5ff07140e092fea61713ec57253098e02097a983c1c50382049a982c1271971462e0e281c1024e3dec16d812923154c0e203842ea603070c0e2801aa5ff050408e52fd82523dea97dc70d00e2362a97cc249049611fa3bcc0c903991dbe3b787790d6d4bde36c86d70b450d76201835d085e4bd64b28978a5e71d6c32052f18342069c00d52cd8a9a1df432f85670c12113496685a30d223f42977c5e10bca159c30d52ed8ace18242d252eb86820bda974c2ad05e91db63bb876d0d6d4b9e40088110d6d4b96334924d1efe1a2a971c6b30d56205a970c4dd09aa4b7e37f847ea5bb1924961524d881a493296dc64925864b667c7868aa5af192496192d59f1e1a32969c68f25a304d448ac91513994b3e0ee91cb0a494b36395846f09a54b2e36e91cb08be4b2607381dca58f18ec31b85dea58b07a4160c92f0d150af616083bd05794b0e1f680bf03994b0620c842511b54afe77f8d6d09123c3295ed20f0c814aee1f2929685ef1b7c11d42f385ee0f5417952b9848e0e0a95bd1b105e14ad647b862aa567064c71452b18ade0582957c06904b54ab63c892ab882619c44554e8f9d16226c747432387d2085c1cc8322a5531b6c11b50bb8d6642ea4b8c897103e0bf44b888a8a54f0564952c7e30ae54a8e1b5806d1f594a863f292369f8303e47e0495f85c224dc4af529f878e0c7a94ec24705e14a6e32285f50d0d08d611a92998dbe1b6c450524d8cd2493294bc29f057d161e0b18586a52b1d8c450529384a63b72939c66d24e54a4620488a8a517036c945442d872a10b2947c22306854a363c888aaa517033c00d528984460a42943c2ff068d4a1631b8526a507148c940c6d908bd49fe126837ca4fb18ec293527b847a0d7a93cc70704b949de79d88aaa4eb09a473749a9822a0bba496c92d135149ce40e88a8a4e30b3c937c6db047149b638c87bca4d7088c933926991360b42933c223068949962b385dca4c701a400d4f758f223dd2819c289206549863c0925f81c60b527bacf751155431638190c4a4bb17bc347525b882622a492ccf3d03d1495e3848476a4ab0f641685253882e0bd2928c8251151493e206924d903e22a2925c11705e9492638491a2a48f13a43205245887a13f2921c18f10320e02920c24705dd263e02784930df2020c4c7846aa47f1b5491ec037046d43b636990eca4771f1c44681b49e8f019c7a352398df209028b3c81705fe459a91bc157061548a6914823a8f2701a43c9523582b2060a919c069052948c64a0890300ef01dc041522f815604f4090522d8da21bec3e288830e8d45ce0359196a203440485848278042456c4139172a3d3160c8f4471f80d21c7a915c6ed10d2401a914c0eb030d489e8338724a2671acc8995225807e147422e5223807a08da910c6d5202d170e37085c2a43f1f1c0da51e78082479a4d1c6cb1345487601e814ca4373f341ef4d8b8dc201146c5521980da0dac130521780821b7c1a08238a42b00fc22d52138baa11fa908c6e1008a1182907c0af1f694836259847aa4171d7415952098d6a1ab440b5163803e012c8b1520782aa0cd40c4407780ee0002902c5cb095a3b822e1c04508bd16fe2e185bf0c8124fe49f8220a20704f488151b3895646ca901c335030544260339108a4031b2c223821f09d60ad482e51ff8da613048d951cb8086472a8d9c03f236544260a191089b930a046e4512b8da644aa8fec5af08fd479e14586d5238b0cd411c4ff980e23fe218ac3152389477e36888830e8947460378fdaa39b1b2c22351598dfe45628c7c6f3003e04ac8c751c58d9208826c0c6cb1b01470e378801f026240a28e0c4e30ec146fe17f8380927f24fc0b851bd8afe37f28d4c06b1fb54686379804f025e463e16e918b810240d41205179912645a6265874ca2b312d483f51458dfe224c25c874aa25712bc22e51278e1a097a892c6f100a2007c098912388d2446e4c7807ea227051404f510fa3020262886c13f013d43363e8874c805f00bc1898220a147016488950778dbe08e27f7c031090e08847f79076a13b18b42ef5033806e02727f4c6ab046d3e5e1fa8f649cc3038c2924e5f80c6027272ec6d5046d396e01886cb21460c4c4c688ef0441396601980989caf16d4245846a9c731bec8a24e13806e0262708c03705a537f6365821f1f1611226e4c7010daa362e130825f04723d4c11b4d898dc208e26c3c3d505a9361637082369afb0194895402782a202940139179015135ee0328fda99573f941104ca7806e025a49fcf97127d27ae00c8188934700c422482210aea463a4d0c6ed04e20902295c04f04e2456a292c5250c6214aa4a9c8af203124263c087d28f270bb438382628e3f0bb47cc4547883a0e02084c5710fca0582082d01308d103f618681868153016c8ac4003800636f2005c9c10d15000e07e80631c8602a41439119237603f4054828700c64464380825f05b6433426484bd09a21204721890900ae000c082800b1b12029427a802b2389002e03182870e02097c16d9119020a015c130834f021247346be84671326) (ReplayFast.packedGroup 6 0x1b1c85887d70d6e1bbc4c1875111bd250e390890701961bfc5c78ceb09aa3cba390c90719320c4c13280cb19d232b400383dd07ae250c6769011026213d424d8721097233ac0288be30df61c045c78cf519ba0bc465c82dd18512f8e36785450f5a22343a34721920e32640658ce9000e0c4c4a18ced093632b427a8131202209943678a69029a1c845c7c3dd07ae07140e086fb0e020bc4093494384ca1b3c3e684cb22f21d24673870104da3372483c31304ca032c003890719de13444a187cd23c1250e00380cb062609944838cef09a233a401b8cd5006a0f441ee82cf0d9e32b4676901109ea2b9410b894319d6120c5a1494387a20f5c1ed869712864514665838119f2339c1a183551871241e6748037006a330c1e883dd059e32b40df86330c7a179c2bf85a5120e33b480884f5092e2b945d48c5f017e024453949078bce1b3c31c863d0f9a133c3a486ff0dfa33ac67c85db090a16cc6344313819633a400e80070d9e18fc1ee83d10c66241c67783130f7e1d5437d8b8f193200dc01a82cf19aa330c3c586cb0afe13ac291844b099e26343a488ef051e00bc6734b8f86261bec00386cf0eaa1adc3df890719de032c674801d195a127c5c78fdd19d601dc5ccc051093e23f447d8f93202643548648cf70fba33e25c7c07519de33a465686330c7a33b480884f5171e1e2c66180470b4a08942bf8bf8971f127c00e804119aa36044c6890500ed297666592a319b90c4e0658ce9120e33bc1898c99093e00740038cad00ee23f47c990d50e53226c67b4313920e33bc0658ce9000e1b3c65683dd07a218cc31e8037006a0b3c66185a50afe0c4c3e684cf14ba1c043944a5d99ea0f740df83d719ba0bc497f8cb905ba2f8c6038b99011e02fc52e4313819633a44838cef006a330c2bf863d0c66169401b8cad19da404427a831317f1241e0658ce9195a0f741eb89070df61c0437f8cf519ba0bc46758b8f193200dc01a931f09a233b480884f509060c4c5f74b8f80ba07140e08489231e4c12483c0cb19d2007400386cf195a0f741e883db0c7a241c01a804119320b3c66a86cb171e33d45f28c0919da1f3449e931b0e9221f4449907d19ee33e467387510fae1bbc18a88ef0d513026098849b23863604675898d0d2e2414665804d01012f9624084b9099633ac8e18cec971f1b3c31f86330f7e1d54841878b0996148a483c0cb19d2007400386cf195a06fc66189070f7e1d5484184810972132c2688ceb19da404464c804700a204c427a878b010208b411288fd17ca2e3c7c9816b0889241e66180cb19d2007400386cf195a33d448380371932223449e8ced0262126c8e18ceb09721d2c604828119b924f636787cd09961d12483c0cb000e1b3c02384d1226e1f2c003431399aa330c1ee83d107ae0f6c0e281c1011e0a1c14782f119ce0d0c08e8313197204b452f40cb800e1b3c65683dd07a2011401c8043059e335464c8cc30196241c262893d0f9644de4468744a1071b3c1ed863d1feb1efc3aa874520fa1d22797cced1932123c6568131029a29aa604c04f0d2e3fd44a18ccb0b5e33e40a8932306b6247c0cd493d998632640e086e50e021bfc37e8cdd19d633e40279083199624f42d7908d069e43444a6899708d926ce0e281c1025204ac08e8cb8927b070c0e081ae920f00e464c801d19de24f448387010dfe1bf466e8ceb19f216cc4c7493d80723264367848108a213042578ced19d6449489b8cf4920f00e464c8043008a3354319863d120e1f3428981b511da201c2d3490799de00743678ced0262129400088fd1fca1f2c3a291df111e33dc18a8ce68e431f2c3a440cb8c7218f4132827304d2339c66e90e103161c041308cf919960d3c02680cb19de177c2db910b210226548788ceb095e3fd2065c4c511261d2a003c3dd07a20b549808cf3195a26cc67480450072335464c930b000e099413b827304d233c46738cdd0da6131444987010e95001e1e883dd05aa4c046798cad136633a4985804519aa0adc01c8c99003a00a449e8941120e240c6048cf10e4233b427b8131094e032c00380808e4333c466a80291282240c64c84bf0e422f7c675849524612f7e7ec907f26291c866788cd500523f944ed89391e960adc3628c990c720f5c3728f2f092a33ac992870d0e1233d466e829519f222d43d7804f04862f7c40f87209e5f33549188c989813011466a8cf3195a00a44a0890312723d2c0218cc30072326400e81c118124c9c7978ceb0e021bf466e8cf921a2420c1a7908d199530262628cad19e6335415b8cc307a20f7416a863f0c660f6c2938ced11da13dc2ca8cf706960c6c6044f2f8da6335467980291282240c49c86c5264e33ac91d8cf30c7e18e4319863d1e5e33d435b87530de24c4a993c69722b24c566658cb902564c8a985c039193233bc9858481092612a4993530b80723264677804519aa0adc00e86390c7a48c4132827704e609a46788ce719ba43840c58cf90bbe4c546655231a46200a24d9ccad19e64c0431f86330c7a10f436184fb0a524c2c15b8cd50082330c4d98cef0b4a15fc5aa49b3806e326400e89b3090212842449327a64e33c24d9c447131a24140df8a93017e01fc028804f009a33ac66e89b319954c2e319863f087a14a46568cf307a20f7416a930aa64f3f6c67553258966)))) (q (q (ReplayFast.packedGroup 6 0x82a7f3ccdd04e233c27ecc98b1449301e37d8c069f8f1b3c1ed863d0df63fd2652c1430245308e36787489737070c0df80211366480c652498b800e0f7431c83d70c7a0704656898b197204ac0968c9919da01840318065263e332c1778ceb19de17742da8bcf02022c0a500ccdd19960f5c1ed81c119ce0df41a88bc50202308a4c5c05f00d6019c64c813119da332c6758129037e18e431e81c1041a2e6c67785dd0b6a280454c854b13153ece34f85609e5f3ecc7978487093a34127d9ccfb1a02124467f4f2f9e5e341a483c6d90072130c4834f2f890a343a6d5c43b041536067c5844699531d5486d4c698386071401c801a97df0f741eb8bee98bf1efc8a746018d9e1efc3004c398ff61fa2604c2810e8d301e36783db0c7a1d548fb86b7111621fc3f44bef85e24c1a5f2c1bf038208324d9c023003e32a243bc04125d51b96028902721e11b5e37d87a08c031bec89b40fd87ba0f5c0e281c1024e3f1c83f40cb91fa01f2054c7c10e06453a03bc755206d001e0038cad019633c407e80a919ce180464c801f04f212a403b88fd12063e4c7f289e110d221dc67486bf2162401c52e8cf70dca1b9c67c86d70fba45fc67a4877838607144d9801a8c03032c67880fd0152339c003860110ee4c025efc14b013121de01c8037006a33a466a8cc304ea396a300c49d10ee2f922cac26b19a902a607e80cb19e2070c0e080a9035a0d3c1b5836f19ba33e49808bdf0c02220442e91a714ba013c4ed8c991f2616525f3c1c3037e18cc31e81851b56060a054c0a926012f96240849d09462f8e6748ced10a31b6448340a981fa032c6788cad000e02a466e885117bf12a424e8c9910ef00e467448518c021bb44408cad10a21c94431872890a300744ed89e11f26240c2ca807719311806135827119aa00dc64c40a9999633c40548039006a46342ca8ce9198633e44c4849d0afe21742db8600815302a4675870d19e2220400e8ccb0bce18e431e8c9909522f7c67488510bbe11fa428d0e104ca09f403b8cd511fa3e4c7f290b10892088467b8575061a1b5c43b885097bf01342548881003a01140218cd5198609dc8ad88fd1fca088418d872894bb1ba442e87248153007466585e719e206fc31c863d08c61bac24885b50152016c2ee899113323e4c48285951932280454c807f09b211444c5c0c116ad165601c803519d2260466140fd819633c465681c119de4c0407e859519d61bac4c58c99007200dc6748cd5090e09d4135931f19ce3374676918d21564c4467c89831996404c02d90989317099413c849504e2339c66e90e119f2014400e81c117364c44665911b2135165607e9301003a33bc0658cf1195a262c2ca8c98931703f49808cef019633c401b84bb19aa09ac7d98cdc8b2b09940e181c504ee09e41388cd519ce33747ff8b8d0e1a33a4250920d19da42ac09890e481fb032c67893011102262c00e8cef195a001c1ee83d101fa120452e8c990942129c24a8ce919da33ac0228513059e335422c8595044225044818bdf0d621f3c3c54a5d807233a424c931f19d906de0e181c10b9606ba07ed30119de32b431f863301fa00e498f8ce919da148c27a8acb01262d0a07ec0cb19e24c04440898b003a33bc6568007193206dc5f18a5d01fa339a5f1cb9b0101220635f86c119d2011466a40fd91fa3f947c9801d17c633e44408be517ce33a407e8041198647a467b87dd066e205a07ec01d037e335407e804697cf0074022804319aa330c110830d0636214467b4be59fca3e4c00e8575089233a40228cd50b2a08825f1c90313c21ba439288570e51298e11682ce94bb240c4f088fd1fca3e4c4d98ce9215633b452e86e70dd633d49928cea94bb47ac39449b3808a010c66a9009198506de0e181c100a2013c0268ceb19ba332c38692051fb2172c0db837b19d233b41b58cf909ea339c3748fe693174c0400e8cef019633c4656800707ba0f440e086b90d561b6436d86d719d20b3c66a8cf7131626cc64c80470942298c2ba8449131a2414477831519ce2e6c040804f009a29725cdc1bf038204a4098931d19d92e36028804f009a33ac66e91531995298e6788c99094233540df8a63171a250407ec0fd04412e360df89031fd636042238ced171a0204028804d19d63f646654b8da30a03045c64a63993233540df81c105360a54951818719960c341d6804d0442250448180810252082a4d9ccf719aa33a41e881bf0c660f6c31e8035198616ac1a5858306362f9c5cd8c0b011e02fc531498b99aa33a467b83d10c660f6c31e8277193200d466185ab0696160c18d8b129287070c0df8184920f144c22e45958b2e1654661831b19ed1c8634e843b041d032e0e181c50196006a189c88d1279032e0038cad07ba0f5c00e80cb19d20c4c132890719321c84677849f1286262c37d87010dfe1bf466e82f119d633e402789b3223643c24c5cc9919d233bc24f87cd0d9e1d243a384b5131633ac3aa805117c621d497e807e90eb127c47e88fb1f26404c86a90f119ee21d467c4be380a232e4052812b19720f741eb8cf505ea44ec12f8b8f85ba33724a1c0cb19d2241c64c872119de127c1898265003a001c3678943171e1d548fb898b8d6e21543ea87fb19ee1b1c4c54b8f99de33a436783db0c7a33d43e58747110621e467b87e919f2) (q (ReplayFast.packedGroup 6 0xa62082c07f004e33cc0df81c519d6014408288ef010223f47c98fe5136632bc07a803f007633a466191e90e5132be27585190a3e33b48058ce89367009c67982b5059a049466a48ef837e07144d9410580a233cc0df81c50252041400e802501de147c67441058252009c67981bf038a04140778ccd01da13ac28f8ced056a0b34674900b19aa26344778124820b04a43758027037e00f466a8caf01e60ad40928105127132be01f8ce911021bac2759193088d328e28c851f19f926ce00e8025004633a466a851f059a03d212ec51f09ad01fe00389b300d2337403f901119e20974376898b004e40a467549b380fe26cc6754b8f87b618f444d87e89367001c024800f1316009c67884950dd626cc00f902893671bac24a8027194626cc08288fa93672e3c86d8cae84bb007c656407f800e01d4013807100d6097414a807f000e01c412e83d700d60f74177800f004e33cc3e18cb313663372659c4ab10a126ce67a89b3000e01244c58b9b129a240c0408c0799e212846744b9b8de609045c6c2dd197109761eb800700d60f7403882ef0092009c6798b8d0f86097467a8ce919ba32e46788cad0942463a12ec4ab04b91f0e3aa87050f861e925c7c08122c62e6a5c6c3d7000e01ac1ee807105de01bc0138cf319ba32e46788cad199633b4376801f094e46848b18cf511fa23ec48187550e0a3e4c7a589e1215642846748cf9214a33dc35e87230f5a22bc3d1425d8a263fb203fc14d1fb1009e679826504ba009c7f38b8d0136001c038807f004d2e36678827719a9009e0138c9880ff097443e8265202233ac6788b8d04ee1bac66a8469013626644c58cad120a007c03f487d99e209e4673425d84ca1b3c12e86fd10fa1d543df90f323ed21f667a802704ca32cc04d8c99171e001c667807119d6097460386fd0d9e12040ec874b0f9a21f498c4c078de2009c1328cb301363264656801f000e01244c59122971f097437e872184ca331a12ec25d004e0994659809b1932001c0368067199e301c67a8cb9000e019c1eb806d07ba0bbc5c78afe84bb009c64c825d0e02333c390825d07ae1c0431c86fb116a334c65982650d9e026c003800f0472009c64c8ccf066e479c31e86ff1cba18cc2d387cb0e9a10ec46d8f6124221a7c26a4cd3804e3264380888f199d09761328cc704ca1b3c659809b000e003c11c802719320f741eb83db0c7a0e047f88ccf00d2097417a87550d6e1ff43f44ccf99ba09b4673409b807a026a659c0271932009c6598ccf19a9331e3678cc6999f1c04367826504e6339c663c88f21ad32ce66e8cd504d2326204dc6db059a08da013c265004e01848da8006804f333c04d8265198e00d41328027263e13447fa809f028a26ea013c02704ca32cc04f8cd319cd32ce0df81c3006a060c0c2802704ca18cc31e84c9097a168c40691f7196633060458cda996718e41ee83d705e218f42ee83db06fa06fc0e0820b041a048c8608a0199b232ca04dcccf0d9e099431c863d0b2a026c98f84d1013a027c03281451376407c500860b0bca299637e90e694031344875409b8b2a009c673809b099212f450081c50386018c00d4a018c7218f42ee802707ae0f6c1be8ccb19820d446778ceb0b6a2c9a04dc265004e16546738cd323b2026c02f806519ba332c31c863d0bba009c1ed83d706fa0f741a882ef19de33ac65c85b514022992669c63907ae0f6c31e814b028a001c031806506fa17746758cef199633462da8b2716920d442458ce2999f33c40138265198e33741378ce6998f018c6634ccd8a324112664c13b000d32ce31c83dd07ae0be431e85dd199e32cc6648ccd19a2334c2d98c2d85ba30b2013c02719be01846654cdf84ca331e88c800697cf21fc88f4027804e16560078033000d009e5f3802704ca331c66f80630b2a301c367806500c6017c0df81c5137633648f1887f0dfa022c3a390450f0203b266fc265012e336e0a28006998f2f9c63486d904ca017c0318065198e165460391e319b318e40c7863d0bca0f5c1ee82ef197233ac66e8cf519f20b742dc8c2c998f13242caccf10b2a33725f3c02704ca1b6c0508239046e0cd41668be7198e06fc0e08daa998f001c319863d01164a0439085a6997f1c0c3d24be7859a26ee31f86330a46001c032898b19da32b467490b119d5009e0a58907031e099431c86330c7a027c04b8481099a133c25b804900be018c2ee8be70b4a330465f86db046e0b340138d01198e341c4dd8d0e804f1bb465c8cad19de33ac0138cc2997f18f431985a50c72063c2ee8cbf19be33644dd8cdb04d6343a66ccd0704d6336266fccd704d6340265fccc704d632fa660c63d0c66169431c818f0bba33946708cdf198226ee2da857f16d5078e98890ac83c307840f189baa34f03bc4c5493f8d920c6c49f51859e9a087a8bfc3dd07a206fc0e280ef01e600f41685179891211a28a2c03b01d944ee0949028a24f070c0e280710035446e1b68dae8e4306fc0e08720a0631b2c0189031043d439631f81bf0c66071407980ed007e148286dc2790001431e1348080a16313d42418a71011631724a4c2dd0de6252284dc48100fd426633881e8a107473c223507d80d2049a813cf41085d4046678849519d5402603891269fff255c4bd4433886629227fac1c3037e431a7f5c1bf0382) (ReplayFast.packedGroup 6 0x9c1eb806307ba017c17781c119d633b465c848d17e2309c5e48089020229aa0dbc1b719e11ca688b80068d4313c426384cd0b2a1a8466087288dcb06fc0e286e48e5333cc0df81c513761b9616680ec8d4326ec24081450d37335467480310dc9180602e8a0289e300bc64c41b7805e06dc2688c98836f33cc36781b709e21c0489b44f199e6180401784f0828f051c666457b80621b2c10f44f187ba0f5c1788c9919ba0c4c003803326010c4e67a805f197206e616e8afe836f1f2c6794167837e0714076878101dd01fe36787550f7e1bec35b874500fe1e8207ec24905dd01fe1ed863d105a477c3f4402f805e01fc0138cf3036e33ac0dc816719da0c4c3508cf501fa001c2bd869a81fb33cc03f86cf0d4233d437d80fd0f7e1d14189802f036e33ac0dc802721fa33a4372812909e2223467746e5804e33cc0df81c501de03b427582b5059a335436587288d4333cc18980fd02ce33b401781b719d606e40288027037e071437891c3205211a46568129025e264487e80ed19723e4c7f28ce9059a480466a4313803e23bc65640fd82ce33b4679802f036e33ac0dc807f004e0c4c2628ce9004a03f437e869b260103f603f8313098a33a40128cf3005e06dc67581b9004e0f741eb81c10d4203f43728cb900d2337437c87c305e244ec09147c398be33ca394c4471f16087a372c02502ce33b4679802f036e33ac0dc807f004e04bc81486f118be33d2350c07f06261314674802502ce33b4679802f036e33ac0dc802719f21bd434d89b320511a6e67c869b025e32e4034806719ba274c665469b99f21bd4814431382ce33b4679802f036e33ac0dc807f00ea009c67784d50626262c656801f23861b9467a8cf90af71efc37d914e862733cc01781b719d606e40288027037e0714477851f01ea411415a82cd0252335404088fd1fca087c350902882cf33cc01781b719d606e4028807f0d9e009c0df81c50f9a078467483130996059c677802519d6014431c863d000e262c04086e511f621d45cc8cf91e96404c37e8a110e8e3374126806d0bba213a189ccf300fe00bc0f08ce9004a1f340db8ceb03720144367802707ba0f5c0e0831309d614644c5808109e223f447d8cef1f26404c7e391cd19ea335489a81d919720bc4652431399e600bc0db8ceb037201fc0f08ce90f9a1b3c01381bf038a0c4c67784f10252469a278c02500a2020437288751eda33e2189c7cd0d3615620f0c4c110a106e62408489091e2f8a0dbc02f19e606dc0dc8cef094a127c6768cb319d106e60db848101fa01ac0378ccb005e449c66e804f00fe009c6798fc719ea2e6c4a689030372262c656801f264506e624091270dfe01d40df81c521fe33a424d8ced0f9a146449e91e101ea224c1668290836f03f40358cb907ae00bc89383dd05de3374027807f0dfe009c67981b9195a463c0db41b981fa0f5c017912707ba01ac1778cdd009e01fc37f8cf3004e23bc04188fb1e962e6c0dbd0ef19e903f6980802f80fe33cc0078007007e33a401784890936127c6758ced19de1bfc189402f801e001c01d8cc3007a335401f8ce9003a01fc0138cf303c233ac07e81b719ce396c0178cef009a1a5c66540fd83c233ac0078007003a01fc03a802719e603f466e8ced037233d48d08cb7197106e637f86cf0eaa1efc0dc41e1801e001c01d8cc3007a335401f8ce9003a33cc03f86cf004e01440178ce7036e078466e8cf517de280c65c41b78e0206da017c02f212e2502276c13d204107863aa87bf0df606e635b914f171d06de1428cc6805f1b2c0174125945605ac51040fd8dfe003c003803d0d9e070c31c863d03821f3425a8ffb18461d14148887f0756224c0d685de80ff33cc03f80fd090243f460340fd81fa33c2082c03d003503f603f807519e606fc0e28105024a03f400e8025004600848938ca30e5203d40db82cd1c8503f603f8105024a03f46798ce919da06de36c91b281fb049403f802719e606fc0e280fd001e012467681678a32333407a8129056a0b340db40fd82ce049408280fd004e33cc1ee83d719ba33b402786ed0f86462c17740fd82ce0494082807f00ea009c1ee83d705e233746768cf5009e4c0401d803d19860a544138cef096603f45c68be0836f40c466a4167824a041403f9127007a059c0db812900e201d41ee81bf07ae07047bd82f520123e8414d83a9041506de893803d007601c498b8cc319da04a40138cf3037e146499280f3056a06dc025882719dd06de65a91bd1979059e03f8105224e00ec6618027020a01fc35f8125000223f47c98fe508922604893803d0d7e06fc66a8ced19de0884259816b1521049603f8105198a0494007803f195e00f401d8027037206fc0e08c9519aa33a44408cc3196e32e40258081104e23f46778f931fca402c2248221036e13b4278857b06320c440b5816719962a0c47080a703c132de09e81c1204132be0e08129025e408465c49b3825204bc7e2412580fe331409289b3004e333c65b49b399e606fc0e2812901da26cc7c58cae996f32dc0404ccf99e623f47c98cae996f070c0e28049003504960829127198a01fc01381bf038a03d482282b50252333c092894112060204027804b027a32da667ccf3038a06fc07a82cd19a9331603f88ef19e51ca666b8cc50db6026c166823b066a))) (q (ReplayFast.packedGroup 6 0x496e84690ac99cf10847a8477b8ef6339a92ac0e5059d45de0d483809caf197472b49f9a2ee3e8412d806d0bc11fde4fc87f696eb19f42128b74a4a3211445a495f8f22257a921c819173549063199295005d48fe3bf83cca4773e4417948538e06214a678c3f519e20d0a91cc22305a548c63cf879d21cd48ae3c082d29ebb4aec1f289551eb948a68bc8728a42708a41a1520d8ec6226c15d8215068948163858e5ca26b226c1a34b75a26a2dd472e520391360d22900c64d039947ae7c885e082e711c42f0416f82e600140b751e99736479e79e81e6a3c32e6c92181e6a3b318bc31d85289f834aac7e09098a39b18b494251c785560f7a8e1c3f5045e202c1a2500b8ce2402a1abc35705bd25fe536897ea1b703ac86d4f5d92ee10c249acf5d126946f617d896aa367103c0f451a783860c047a851238236448a8d0c8450701467e0bd92c89af7373c9578e6492af04042078d7a9253255c49449098a9a24227ecc77b1fb1464e0eb80eb2579463e0ba817b0035462e3f5886ea2f3249421851639e8210c28aec44d0a4941861fb9060a29f1d54168513b87ea0f6419582cea26f05fc1095135a2c23edc03486e4a2431aac8904b758f263edc03681f4956f2dd40c98ab6a24b0f641e78344a247046400d511789b6144c26c50ff86061fa2879c345068e010411b50ef8a5212fc29350ed87ea05fc32e81dd059a0d22875c3010035439e7a883030d6d438632c844d19fa168a86dc66103b9435e04d834a9b6f210c6db50d58492046c17950c1807a0d2a858c2f120620bd241ec3f7037e0bfc41e50a189c61394159483d8846210c41e9074a12f00fc26e507582160f7a838c03d20e140c60348260a05b0a7416b502984460a52808c30307bd402e08081e89ff71abc355884e9feb0c0c1a54ff18cba07727f7c3df05561ada771c3f51dc53f6611782d29f8b41447e2806b09b53f1e85686e49f8b017c8284f83807e11827bdc01903653dd602f86e49eab1374269806508fd3cbe031825a9e4311342904ee5845a0b4a771c2d11dc30c941ef4e5d8cfa109445a4e5782fe07726fec79f0d6d36de41e86b69b0b15a42d14cf785564702309c61319ed35ee33781e89a130fec07582d49a0f1e748e04d05883a0f7a681c223079a0d0a680c19319ff19bc0f34cfd8c76148267dc3f502fe03ac0ee4cf9854e3ce267bc44d0b5133d635b883104aa0dfa679c22b0d6d33c61ec82d6906f0cac16b4831906220dc35b454785fe151a677c2230535339e1fa822f19cb0a9c1684ce38f2e1e6435b4ce18cc24b3a66fc4111ee9337601d92288a8b120c2a24cdb912e3e0a4a4c055129133663658fee930b12744c24cd780863c825c6c6dd1719334e208928c929b199c4a641e38506078a668c05122f1333e0109322999b19c492d4ccb84de48aa664c3f524cd14ae254852a998b123c8924cc380b6395a660c0311bf932f62fc919e99770fb43bc4b9b8ce22e6a5c7c40d171d32e601891cc996f017491c4cb58dfe43b2659c49f21a932c6382921290bf3b9442b885f10ba3b8a350c6db0d411a6619786988b2b1b742ca4caf808a3612656c28d247d3296264915c994701c47704c95808a41d262fc1bf07fe2284611c7830ee219042b686b6980f104c79f8f3b0ce22e6c0f38819031e177a5f8c6470a661a3215cd29f05711de6327877897df193c21789250ef12f8e7f690fd059d2f860be81dc9737104c4544b99848e3b725c7c66d24a12e3622c8661259529b63388f3f1e76079c1aa88a88e53193c3944a118cd21a2a501c80d0b4d280612587991edd274e0df8f52914f199c324868a831b06340f343579e7622ac453862906ae25aa4ddc38f077526ce33588970d1a3e0c4e0878d1e7e415407c81e893471a2c4d0cf7f115125362f48f549283106c920493d88123dd2477c5030d190f361ec83cd1103088c168487585e20bd4055926290a30fd492a8344905b16cc6db482780d2415a3e1c0430b224a023dfc68104211ca606081cc8dcb10948e346a1807a0b3411d43c38a16146c320436384fa43821b0c36307860d8234dc04f13411a0e7c98fe513451656021868289e313246bd444980621b2c224431380c2377a120cdbd1b9609a468a41058386071408241b78eaa059e38287a0828f40b4120407f80ce049a017c02f1932051c03f805f199101fe0db8cef028e059c66d806300ca04a40a581b7090233cc18990fd19da0124240802719e6122c2518cbb1962338468380a500fe2524684431386263414681849719f50c4e1898cff091633f2189c4850906342a0b3c147004e336c04580891591051e2ca8cf3028e12041898167000d0c4e0a384810b2a009c679808d144a262c0b3d0450a3e059a0a3c1b719e618e431e8147000e262c03280610bba0c4c6788ceb199633bc27885b514d913c6797890719da12342518d048627051c0038cf300fe0f5c03183dd00be0bbc1898cdc828f16540db8cf321fa051c980806500c6017c03081671e5e1bec37e8a0082cf33cc372869a828f33cc2ca90fd028e02642ca8cf30dca06dc0328f2f0d35051e2ca904519e607140df80ed0f0e059c0a381b70c720f5c1ed863d23b21d2414791a309e201842ee837d19d6332c6738cd119dd13c62ca8098836f13c40db806509761ca20dbc4f10d421ca498f81b70d42) (q (ReplayFast.packedGroup 6 0x1b7440b5447844e0a4a493c3eb124d40b610a902c924f249c9f35445816613a2a21c019002e048265fd2f3197d510632c86410a1a16aaa1fc7e70ade0c2aa1ec3fd0f1237f47b047f5903e1fd2a1dc30706fd50e6123841b1e7950de14082f2a86b091ca19c41b1edd4e7e204939ea86315c43f4435d85fa0d72a17c7730f410d761c5835ca85b0c241ef542b803203baa14cf3f1e763f02a13c5690b4d50960099046a8470f8ca0b5421844e205a456c66d1159067648e8199833a00240cc541fa3ae0a62914c3e7245110ae17e838b0855249e0b58926a83b089407482d2a83700cc0775419860a0e02a0bc409282b0e5c217541392ea3cec9394971903e25c247ac8f5077550461e185a2a7fb0a4c9fe8298a4f7063c40c878d1ecd25c6206838d05fa06f43388b9b199a25c450c80f9053a259493d82eea81f1d8c3f588a08daf0a6436b82f2a81b1e3417852518fba212a4afc41f24a11fbe207895e8fdb1fb43f786a8a817003c090535581f24a5e20e93548ef34a5c4948778a8131f74971884aa80f091c7b35405848e2504179939187b24e42a01c7430531500620d82470752500449b8a1d17364aac40c878d256d50061d484130ce242640f380f9031e4ffe4a083d91731466e01d919aa4170b9c90553fd806e0bda9fdc24723624ae40f58940a7df1b6c9f753f984a60bba9fbc30507bd4fd601e93f38daa08e29f8c2771d114fbe01b8238a7db3cfc79d91e107b23f029f5c6d505a545762a6915ca7d31c0481853e787d619340b581caa7cb100c2174fc188263f02680c40b1a014f8e0ad830aa7c3244c0e54f59808a3622215c42b1eb20c7a4b1c9631265249e4938320a6c3004c00b80969bfb0b54168803d20ed1fe601e803b06851fd69b089748d471fe435187f485770f9415d479d8f3a37f297ed3c725fa03c29efcf3b25214f760d286e4907b06fc1fc842105fe20ac40892e7107a1e7c72e4d818d9636029edc3e5057d4f66810806b00be135a9ebc00f03094f561fc936d114137ae6f58da5025635aa9e9c0f726e54f461fc92e7279f0d1c0208344a79b1ec474653cb806a0a429e4c1cf26ed4f1e00a800f01e129b62068a6d12454f16338841303cd4f0e1fc88130cb622829e0c41314d942662099098a77f115c0c08fa4a77b1964294863b0b554eee9b98037068532e62408cb896ff2dfc5b685f716954ee63598746a76f18d40fa53b588de136a9d9c2ad01aa46e29d8c0f103b94ebe05c816303b94eb63c693ab81f20bca9d4c6b50d62213a9d3c6090ace4e962268fa4a527069494953a3a33e448a9d0c23306914e7e4e788aaa72322bc9c8539d84a64a4c03382f2a7370fdc72b817f26ed496695584130ce249629ccc2f505e201a4810539784ee34e29b9c34326e608da9cac24b05e54e4e3c688a4915b2094456539185ca0dfa9c7c5670c124e3632c844d0b454e2e9a782f2a71306940cf801aa70f4e0c03682ee86b310343388b9b06b2079a9c2c03b007a0d229c1c2f505de4cbe38382609b0336041104ffd8cb23ff2905c0b1241535e69978d79025604bc6ca53819eea02628cfc66107ee467a9bfc5ad26620772961c9132585468621281a923414df62b385ab0b4e182487e537b8ade1902909c3f702f6484a9bcc3e5086141864099060a6ef4dcc9118342a6eb428429351e18ce2104c79f8f3b23c14dce1a186df068d4dc603781b2a4ff107493f4d0585fe34129b7c34507be085414e82ba99e705fc8308349060633ca4afc10112be402a9b6c3450db643ca9b5c2930536018c1315369a1420f7a9b3cddb056e36f29b2c10119994d8e32f877d11414d8679d8b9aa6bf24a415f43578822256c1ab535d881210c29adc60b1e894d6602f8096a6af19ec0fa517785fe45da170c4110f220b829aac67b035207d29a9c70910954d4642291bea69f1c2c425490f921e28726bdc23f072635ea69bc2751cdd34c668a8dcf04e636f2691cd311a4609d469b532ba07e3dd414b92858df64caa337c2ff10224b9c6db9284831b19bc0c6520187ce480295dd33100664aea9a2c7a70e1d49d69a28e4724ea350a9a2d34504e209dc717534d834a067c81f534b8846236a9a4c05f00c60bba9a3c3d9065a0b42999c2f500ee0bba192c3f5064a4cca9a2cd2504d634ba9a1c461242200fc167534187ea08b492a531187ea08b4988533f8b5a00d400b8184a67b1c043a351e99032063c8f44fb180c63ec299dc70105354ce62b6882f0ffa43fa8f3c4130ce2479c955487d90fa326299bc4871ac13cf62098f3ca66b0bfc1be4f7580c23dd2999c2c507bd4cc601980969af334546bc81311ba94cbe68a8d11025a34fa996d0170e8e4cae37e88b4a653401482f82d4a64f207c6664cfb8cba33ea991c05f012e004408e531f8ae6190298ec66f08262e3c0c991e6a51b103c946531986560f7a98bc3f5045a05ec1a1518380be460a98ac06103654c4e4b28360a62300cc167530b80ce401279ec2a705de3dbc07c878d1e7a4262983c22f10a14c16030805f03e94bfe03090ad25fb004c0d952eb85ea0bbc38392cf80c60982965cd971a8204ac6eb52bd9d823af43d78ebea577005407752a389021c9294fc06320ad4a5601a8348a51b1e448058f3d9e7a4aaa942c24f06fd49fe0d2927ea463108c91852678cda334a931c1290421) (ReplayFast.packedGroup 6 0x1e4463246a98f9a1d22122c7d706b61aa44a78244a40f010490350df8d7e128486f5571828627caab7c5af215d55b63e88744aad71bfc14c556989f6111a8b8c4a122e1559e38187aaaacb170c2a59210a10713cc36190830a91558e3578572aac30054274555f8df61c1c14a5237865648daaaec6ed0e49556e37d87c50e91474e8e985aaa7cb284428193e4aab317d43228a10aaaf1e4466d5555880e19ac4d64e37883638daaa9c39127c9554613f9330a4af174c92b4bdf80c22f7aaa7c0e10a49431e01190c6a07b1be481e554d8de2237aaa5d1791e65521633494852521552631d86310b4529d6339926494df5524537852f14e9552629d853518c1551e1398e48aa8b05142925543881a268633489a0aa8319642d14a698a7214fc5344839994620e47c853d7802e4f5aa9fc0e305a554f632b81dc9e8b19443038f44aa772024a7555398f7223cc4e35537872e549aa9ac81d1e3951b6a36897caa671924510553188525232a97c6ff08ed54b67bf868eaa571dc48e055298722549ea71925caa4b1e0c40788a0aa47104c939541587c65052a90c6670bde1a2aa8fc3eb039554760349308aa3710444d154f3a9e6128424a8e92aa3323dc1dd53fb87524fea832c87320c9341e1578d06a8630c24a184cb180de32c2a8bc3dd005e1d8c1e882d49367104c4d94c5f8cc6317a15cc3e9057149ae1fa926aaa2b0fdc8c790eb069545be1f3916ea85b070ca1653078da24c1a93bc66924ee1a2aa89cacf0be62b22a88d4c91dc2543e6ac84991aed451e2fc9146aa1b00640c2550b87da0732a84c91329992eee334866b177545be8b781ccaa0f34fc1348e6aa99f1b4ca674bdb8cd219ac3338bdaaa0b3a5469f84891d45540e36e8460a8ef0404a3b550180da1c3aa7fc06d20d928262038a08a36704048d954fd8b2a4492a7dc015001e03b2497c92f0d1953e65c285f916a1395628f8e54a9ef45ec2ed4bf98c8e19145fc54f585621d82a79ce9909123a9a743cebd1a8209e474354cba992532aa78c3e71359532e6ac94cb1aed53be6a18d3b090e34f2a76c63b0c62169aa75c3f911415216a428a1c934326843465277a4ee2702a74c669252127567428d3f1cd63aec4ea8eb8a9cf0f4c1e58344a9cb19a420489aca9c7140c1dd54e18032004c07854df8606410a0acc1590309537633188a0a9b7484426b54d98812336aa61c0692985535e1ec82ff216153567d082989caf0fdc72b549fa93e28c28f6c56b23d952461819490a9a7128477e4d0583823412a68c77f2785533e01f845ea99b0f9c0e654c9a9923c142448f12a997121c6b154c9892a128477a54c7a70a4172a62c18f0bc151ce1fb918f21d651caa61d2af1de246faa60c6470c8a29ca194c3f9037e198c1ef8329114152fe69f826d1cd552f629a8b438a762d0aa5dc6d10daa0d12a5cc64525c952de369845ea96b010c1a454b39e824de2a58cb370bd22ce2a57c415082e3e825d4c6490c8e19145d4534787ea4d1aa56c64725c92fbe1f68bee94874b9452154ab87f24b9c45049a38cd2268aa54ce451cda09a46a054a78cbe148298fc301263d5296443834aa63f0c0c98f54a387ee43ac8c78346a94306fc331864083cb19ac47c81e4a93f17e451f549d8ff203d2a4dc0dd003547b618091eca9331b6c91e5497880e10c2a4ac815068952464019042823b0044007811c9c7738ec51f513187ea3fba7c1c91319753b867858f17092a35aa73dc41f1169116636c84589cab1b647c1492f925e079a160c66b0582079a71bcdb7116938c62fa8a969aa752442f785f516d50cc61988ee09a5b0bfc8984d27958a2b5c1c88ac69a4734b46a98d2704d609dc6914d539a5a09e41378d229a4f349c1388e309a5b34b46a9826704e6348a6a9ce7b04d2354a696ce551c6e09b46965493959217e456b549196f217a45b8548f87b20f3c1a54e6fa91e399473782791a5d523ea478d4304de34e2a47c27104da3a22a46c6810425522e0338069266952261fb81bf290f43ac1ef548592e61a32a41cabb0bea2aca919c05f2465520675f8d97056e3912a3fc5f5159d51f6335840728f71a3449781e8a8f3409c0f45477881e4c3aa3ac0df042151ce0ee801b0c5e0582a38cb370bea2cfaa37caf10bde2baa962c66b080e4b12931c68124c532f665e8b790bda2d3aa36c9730d1d379651f8391145936866f28d51025636827bdc0151ef53f0679d8f3f054e106c7e05465997624949bc477981921da43bc4b29838251940fa43218fd60c8255bcab7165151ae34d90350a5551a66f08372a8cf0eac12391b11281517603682629be337c4a2e8de2a8cb0dd41ef546387c63d0aa2ec3531b9936d61a88db4a4ab089492a437586ea5172a05c01128155186008800f023d517e11c80170d5e0c2aa28c07b28a151760ad945b8fca0c2a4e7c9cf171d436e1fd90da97c319741fd80e517c151660ee9217059d22b620688aca017104480554578cf6429a9f6c41b27d951562d68035002e0622493c2fd124d243602082ce821b243408652f5860a4bd2a29c82f0ada176aa28cd411a86124469e486f903221baa27c7811a11513601e81dca5eb0eac5cc432182c60c824b8c3e912e127ae00889eaa4f703e493d51e98836091c2098671173247a41bf435f85fa100c9f292f506bd512e1fe83dea893))))) (q (q (q (ReplayFast.packedGroup 6 0x22f45f484db176e2fa426d889513e61784620891b28a229fa5dbcbb717d31f3cb204bb781f222545db878908ba54425dbcbf717d22edc9938bf4ac6b105c1f782a7059e08b48d38f5b1ea6575c9c191231f2e1b6caf08e6f246258daaebc3ef054e0b3c11684171f2e1b6c7ad90110656469c9a492412c7e586c3aa87c11b5248c4891811521ce1bec73796412c86575c26d96352c7a54445db564387de0cac7cb869d113a077410656418d3e157486d820cac7f415403495e0ac7b105c153924126923e5c1f782cf0db63d6c7f684db0f96233cb1dd33d202e5782aebc417054e4d241f782cf045a3e5c36d8f5b234e1dd487382572046578489192310df639bcb1b432b854e0fbc20b832b2276545c1ef524180d601c4177432b882e0a9caeb8f3907de0cac1ef834124815446a6495112b0658e6ac58d54abaf1e14b1c5397abae58ec13a9396ac77349413c8e3cac73105c3b1802f054e0fbc808803b234e21d4166875521ce48c481b86fb204634dc14991232c6f105c55096359e7a2b62b19d12305e958c600a800f01dd409e81381e6ac5f19442268f9f0c2218ec2d2562d84fe4b3ab15c64f018245bab14c7891a1146ce2029464a2c7101c8b191b2aa570abca9550ed902643b49e1562792f60eea09bc915026d58963339610ac4715bc0d085deac43006400b94a2ac3f210441d86b6a6bf02e47ad52dd8cd646ca964c0bf26be4b72344c3ff0cc605f496445898bd2159434491750b11586e153961aac3b0a9c7d3961b85de3d946d482ce924b0f9c49295ec925b19340b5892cac33062c8d584d2aabb0dac7975185804609a4027918504850b1616282cb07bd1f9637e87e50d6d39d633a87a69c2b0d541a88e7486a738a41a98e14a33b13940905067891a1504815919c84e31afc027827122e2419caae5617815600ec7a34cf58d620e9c17f86b30d5633d2a4cccaf29321492b0ac06b08f1584e3aa87050d6d324e025801f19255846322868a8b3f19cc2cf560f8fba21cc42746a98d9e1aa2866c88f2199583601f8e5508c21b74450560b8eae422605784e88e4b1bb402782730046422412180830d8223f44818fe513c208841c68724a113013c1398023211155de7ee800f225544be246912f2aed46460329190ab3300dcacc50fb804643ea8afc15522bd1a0e0aa80350d0555ce3808287259d371602884931b89431e02790c6984f55cc613560980722f7ab03c035201d58162b386070b45580e0ee85a50b4e00fc36e850d08b958061ff86632396142c450549b8a7e26b27e1c2d505a202ac7e1508b87b20f3c1a14d89808a32bc7cb8d889e3321e43a64f07842e0af206cc0d12935033606c80cc95872b1c56b839715852ceea588b3a9b531b6c03b4c61820a001a601c013211530066008c0318c1368e275852f1806319227bcda909ee36942798da289ef13dc27d8efc9b533c646d484f51e0d57fe1ca83baabfb179c2ef88951aa557ee1c493ecabf30e6c1dd442d87c610b2afbc8851ec157d61f39552abe7207494845038c92284428195ecabe314fc34755ef822e10847d3559f9e7e3cec798959f2521492e210924a930f1afc4c355ed87ce55faaf5c6490d19577620a95dcabd30e8c79155e78cd2334aaf2c0b925a5578e29f95578822555aaf0c4171edd577e06f82ceab3719a4acd55dd874646faaa3ce8b2a8e3512aebc43b1c8e350c1398e88a58710ec14d4fb9a586270a69bcfb92bae099c69b488989aa222426b55db856e3ad2aecc48d094e3552a83d5071c85575e732826b1d11575608b9296aba7103466d55d1827a001aae7c40726f157362028430aa7354e434755cb882649da0e4c163017207223bcc3ed0ef1572632f8522ab8f045c1094a6f8c920f9caaa4a6994de14cc53455c5892a355aadcc4232b71570e281842e9f073e0c4e155c189ae1852adfc59903b956f63f88f56925b4f9c4968588ab77038472b55b98f360bd2adbc77f19c956d62e28380ab67198407081dcab63037c7ad54138812504aad7c3ff03b956b611b8348ab530fbcad4541790120fe41a3541387c6504ca0b55ab8cb61692492c925039556a617f83a3068d569e17f83a3082a0df2ad2c3b104460d22ad1c41124ed568620489a2ab3f063c40c85e0ab3b14d44d6559b8a6a1a32343cf7f0d0d56661468238ab2f052400355958ce6176a761cec31d49564e33985dcab233aa472082b71b25563e0a5855ea047105c8115405883e5012a64d4c9092612a424f8ef6ab1b19e4320558b890a12446ad5589893a3592ac3c34105a524be335840b125d1a4e3498640a66f128499b55858cf6083aac1c497090a3582947c2ff07ea4a3aac0c14509ad55fe204842ea12f00cc84b4ec39d8616e470f4987a15612644c355698eaa1d6417a54f38d561ac43c54cc1839e40940798019056a06142ba8cc0a9df1bf443c87449f57018c8a14c93825601f2636cfab08364c2262ed4f329dd1b0e3619568980714cc62e4c018a5e14e463a4bf39d6609d4742471d8e3a300c649871b18dd1c7638e8c010e2e2fca38ec7190e3a31b2abec70921494bee022912725f5319e02e90c89883318c6338c41263a2f22abdc4b30ab504ee09d9330aaf3073c99f454580ae04b42a2557780ae4672ab4c02b2ad155d61a785af0625471602091c4810f09b4043557398ce) (q (ReplayFast.packedGroup 6 0x114c97656cb83522114a2b492d8fe224b2b64cf3f126e25d450e930310c24a420c6c8210816064c0c656c78cf649922c6c3ef2075162e2c5861f0b1930be617810117a124360e7890d03115b16113873705355b0e1618330ad83448c0fa56bf87ee0bfc0bf8e572d7e435a9cdce5702fe0fdc9cd82c30685589e4889626ad7f395c17f83f7074a484c68280ad2d7e4e248f650d7a786204c86b56bf85fe0e94909927f0035488e17f928706960e9491156bda1b613a28f4c41b048e0bc4b1d83d9071247a2b5dc65d1f5216aa4e4c9c915855ae61b5836d258d596e40394dd0c26596a7c7d59b0e533e3c39456b78ee21ada4f8c7bb13e24aaab5ac391071a2c32b59cb1907162cfa864c6551141430e1338e6a8893017424290c921861122b58c03b28560612b57c7cd1ed95ab62898458a57310545cc92b9048e0f6440c939305e15aae07083ff0cc61df49b19391239a149c670863b258e5aa625685e4ab37191cacd56a7917a084ab52c43b02915a8e1f294e49aa359c484a4d2b9a5635441348e529a57099c1368d2aad4338d41398e78ad3f108c7b7569d822e0bcab4dc8252b4128164d28a048fef14fc96b431b86361fda432c7d710b221923fbc7f704415a663f490430c5e18ec29392109cbf09fc72f5697858a08da869c05921a55a5602296749b47368c31d93a4ad273acc721826b1cd55a46093814c927f00b449f568f87c65392b46c67308fd5a2e4198e5c9e9310447a45689853e0b82b43c39517dd5a162b386070bbd5a0e210944aad03089c67254f79f2253da97ac65f11413fa608d811900364e2497a473f8e7e0dde14c803705250dc61bb837107bd097e00d82ad207e3fa412f567f895e472a46ec15100a62372472c053014a2392b3ec30d0d4159ee38382ed21b959e618292b0acef01c46e455758b423ef249fc151127d487e37d921e8d071be402e8683128e26441219575207953761ff94dcaceb0cdc83b5101804a127c880567385920b0c1b956718026003c0d9566f828607cc106566d82a20d540cd4e5f806e397ab0ec1c32516545a5f9cbf31c854fde20d82a705de094c1fe961d2516070c9fb561d87fa106c153951720065872b35c3e71fc1598e1cb95c2abb7576c6ca5623a1b6553e3c496631ec14e463be85552a9d0d7e1f1835e88570f8c2154f21883e4e426d1c6591e4130066d18c00abe719a4af94ce78382339aac5c4932b15560e24f9582a66f126499b555180c655429adc65b26b5588601a90ac8b3f181c2cf560b8cf6588a45ac423116958160099620abd31054af455998ca258128afc03b22bd549632f95248a1f143cb0554598daa566267bc77519ed466625b91989af709946bd4357912e0d5a8c9c1bf23250d7e1c5835e8857100c21553c987f6516298fc3f727914bf67bd92fc9ebb10147ae43db87b64c7aa6bc3d329ad0d761f1835ca60f1b3c98356698cf22464a95961eaccf0c1c3f456659ec21e2407590db2cc7485c1695661a4ba3dfca91565fa7da25d2b2ec53f17f5596e2d490fd1c295966ae78abeacaf15ac2d2544f854e513aae1d5c30d15497e1fe878924bd5956071922aaca7108c1ef55df87f6577ab1dd63b26055946327916e8f531ea495652d58cd24b52adbc3fd2b6d593e3348cdeaa970f9caa5564d87120eeab25c3e3293559261f2864529c958ae204962a8e530fac394564786720ed2b22c3f91a09590e20d8386926b4b740808934ac830f9c32781caac7f3ceca74563d8352515a55bc3a5156d58ee4ba8f3f1e764eb684c93ad255558de2fa9610ac6b0b7473553df92ea18749ef55af83e20c9a732c4d5051e134a70bc3f72a79385633195ae86a758d470a83531c2d38561ad8e151cc958d67488e151c513c862a68f20abfb363468882691b0539ce7268e7304d23522aebce3d1a7209a4732545187160eea9f2c3ab0e8622529adc80726b5490632293e4a40721e43a349278716249a7a8c41b054e0bd40df83fb07be0c14183961b1c5b034c072801a9883089414848b58f3622d25fbc6ff210d29ae5358bb78a7614e453e4ab7848e3c8a195c53f1831052620b83ef054e469c195814907b6545c3fc8343068e21d41118105245a4d2443e8acc8c7318e431e85db0d3a2f920a4c4171ea22adc9a38f6102911c765b2853f1469052620b83ef054e2adc79c822f20222edc8d3803d10ea338c38e814917d32d942998b5282930a9c7a98bb7082e3d4455b83cd1e7200f41f7822f2022469c43a8ce3268e1c743408be9028a04f40a4928b05de490403688cf2786228480b904b08c218bc31684d72bfa186c7438bab15ad2fa61538f53176e105c7a88ab7079a3ce401e934717d2075ca754ab7976e0cac55b471d976e0cac38e8ab7859a480a38ec41707de235446788d3176e3d4c7a882a72022469c79c83cd268e4f0c450822f007a58ec7b084610c5e18b4331887517d2412c0fe8145027a052494582ef248201b426b85e50e3a2dfc30d8ab71c592fa6823963127052ede20b83ef054e3d6c16795d7045a3d448758f53270604447cb8be9176e469c891964297d308b436d84171b9257843aa86fb21cd2ede20b83ef054e0b3c7ad822d1ea2575c8758f5327060444653841707de0a9c167822d234e3d6c7a995d72706448c7a890eb02220cb47cb86db065658d48188f910e16) (ReplayFast.packedGroup 6 0x232c163842108020f542ae96dd0cc60fec0df8239059e143c320856f2d7a11d42f0860f111a027c60095052e9941461638681042219ec3fd81f507aa0fec44d8dfc8ff71a04919821103d607c41fd87fb2ea653743c28773105e232c331867b037e41443d394432d7a01ac03485e50bc215b4446870f0d6d1fee0f581f107f61fecba9c011001e0394090973b1c29414633d81192ea6448a3fdd05110e62214b059122858f1a041089233058e232c340855d0ff620160d081a72d7a0394baf8d788ff7232c33d81f507a60f5421087a70ff62012bafc0e52ebb00d470a574d8bc2135c2f38c2724ed201633181bf29ba1e143b9882f2eb653743b9878511961e9c3f486b70e62201492a96bc900b11d4128870e8ff70fec44287fb100a21cc44d85e1258e582c3b086b708ea5af4072822505ad5af60c4801b01a638528c0d73529b90b1e0f581f12e9a510c163905129b90b1e163973f0d4346040c442c78ee6198c33d81bf1c2a034cb5e86a1058e0484320944b00d2017c2b6830b07560a42828c3fb110a21cc44d85e12c1601ac090905101a63ef470a574d83e2198c33d83fb037e0a9cb9d92551c2a448c2b786410a1e5bc4a6e88732c1548ce9198b348fd315b43f45233a4662724334974d077548ce3409233042156862f388192b4148ceba792090cc619ec0df92332eb70064ba9c56f248d48ceba788db0cc619ec0df877f2ea60f5415582a909d21f7c40b975b00365bfc36f92332e015d6e072822505a55d4e1fd81bf05a20b5411380d3102e1ad427487deae9b25f44b99752a4ab0fec92a4c4f99222ffcba6839b29c530fe62c924d187d30f6bad8c3d28a2313abadc409282a493461d5759970a17d45b9575796ce17d45af5755860a512aba9d59b0d1631dc2fa8c72aea314d45a9574fa9ba1dfc46d4c578a6a315a5e5c6450c8e2f2aba6cc79190a14d42fa868eae9714d463b574988e21352ba3d03f07bd4e4e40c939305e549a6845926906915d161118f5b05a65d0e44d9124ae83092c14a573f802e003c0c4573da49a2c9ab9dc1bf054e24340ab944a8a0f141c2ae5739837e463c89d82a928950bde17b86a129b9590e12a9642ae43152c226861109a948064899200a81f2de41cb8b149403094c7b349e782b60bba3f0cf612b6e1b7c1fe877d1eca00f415381c129fe108483b944b14021f8467188eb99ee1ada437c3e51fc11c4e21087eb07fe06fc8cf880110220bfc6829075055a09549c49335070e0e24437421b8e261e544f391708433086410d88ea90db1c64936940f10d9267e4ce861c801b066c840800c92b315acb9046258dca4ecc9c4450187ca14fc32380c30ed25cec5f886250a02267c47b89592e715cee1f289c3139a255447b9739857e0f149bc537182ba4dc215fc0c30ed20afa9a0c423054e06fca2583fd26820f348d390110f0a1e74b195737876a3a12b9ac7850ee61ada3b3c3a504460bfc3b38d04ae670f8cb91531783820e9411182ff1a5a1d9e845927f262e0aa40ba801a8e2b1c543b387bca53b106c94e53139ed60c2a50cd31314315cc638b89f092db0fac0e646938ca61a4a475c8eb12d923e633588f925b95cbe2a5861121c15cb61118f38978b101c5e254ff884207043c083f5054e1dec7cb901101d253fa12cc72b04b21c3ab95c4d32e531c247aa57278be62daab92c3052245581615383fb084207043bd9011268253fe67191a72c654a1e8cf83f705fe0e9c94392932c0a463c89193b2a9db33bc81483a516e948ae075922aa48b030c7ae5243889a1864a764bc588062f12816d5dd29fe57a2314cf3b24850c7e314862712d640b418f461d8c3a189440993c30b521d8c9224929a8ca1da40648cbb078a24a49ed571f87f21d8c44d971eae47102479b8cd2ac531e143ce415b82b658a24d6c405135958a603681b2aaa70ebc0a453af99c60bd2927c22f06890d662098897037a3cfc79d835912d5215e9278f352aa50ae6153962884f7085c13d885706464ebc15c572182ee4e92b8fc34b042a0aea7c1cf8317e129b632784132ca229b4a66571d87aa4782b89c7092e255c6e27184e52e33587cb755717817245ba9a8c41f26a15c561f3935cae2711fc712806b0dc920be41a882f0d6d5c461569388ae1f0e8c0a4570da9e64372b85d3cf27115c262b690feadd339742b3867d0dca5ba42ef5707908a22d2b82c40524515c0e1fd80df03b95c0633d92f103e9597eb2f9378ade71bf4b7f8746addb3eb470a4b8d87fe5bcc5c696ed1c29039e06a80e700355bfe36886cf29b95bf62d192f708b95bee226854f2df3552429156cd8cba069c9788fa92d995bde37296c700d602cc8918120adeb234c10856ab8aaa5aaab79c04323964a04a6e56f1910a5372b77c5670cba5b9c40993c302fe395c87e85aaaddb3954a6e537d9c2a198c9be94dcadd719e42b3842525e239740fa94572dd317943049172adcf198c2b3881302fe18242d35177884a21148bb51db8ade06840ba91daa823159c40385bd0c165042b72c97d12e62842087c113021e006ab71d5b304215b864b995f0adbf1e247b085a11cc15b761ff86632c1a3854021859508c21b64a6e400b8c8a002a11fc23f06c15b6e27186b6adb34a143a256858ce65a12b6bc8131ec15b562db8b9aada71c2483f56d180725b3e0328098ad9b))) (q (ReplayFast.packedGroup 6 0xfec0df806b231e40fc272931905ae1e043c387750d6e11bc2af85230f86149a14bc56d0bc907b6afb8681042244b462d929703da14d4ba595a12eae311a0f6c681042257dc8968c4f0cf607b416391db052e0394abd8c5b2e9e2044400929701a6006c05c8c73044659d44fc847108ea156c3a5884b20532eac5b349f993f201cc03a9757233931ceba782110cf607d41ea889b1e71316e627912d0d02084416391db052e034c072801b0cf607b4afb81bf01f207c4035805f00d217842ee856d2dba5d3c4088c7310961bf426c855b297a212c37e951109b206fc62d96c3044639bc5644c5b90961bf405c829518b531ce17f88472261316e42592d3076e1bf469184d92a25313e896868104220b1c8ed829701a6039400d867b03da073cafb83fb0bce186c2389029252e07d41e983d52e9e20048c08223189e14d4ba595a1188f311ca5c8c72989f179c34789cd11ee313c59a83bb18b60e6c5b34c5b97f22ff45f5d2e517d5313e6278c5aa3030d0c1db808d00e60944b9a8f38a05344b414b82c70d0208440df81f12e9e40a4161832d289540a61638681225a5d3c40888012bee5b7410891db052e034c072801b00d2017c0f8861b08e2073c1fd81bf23021574265877f268e49a43e4902922620edc423870ea303135c40888010d02236c44d872b268e44c2896c2c703da0a5c0eb81cf0d0208448ed80d301ca006c99c88092a761e143b99735059a20bc23a83490c6322442f04137826e1a3a14bce152bee1a0431882970c36084416391db230208440f881bf2dba5d3c896832f1f7a2004408913126a615743bf82d2a6a7017c03584d70e56236a7e2c53f18eb14d463a42978d0208440f682c723b618c4afb918103e20a5a392d03f00d6178236cc46124221b4c36c8fc4852f06fc34096dd2e9e44b41978fbd1002204419c806b00be01a489885e10dfa136414b8d232926156ca5e8d6b1e2e544476a8e430e4a39f28c0c681042219ec0f681f507aa0b1c8ed86312bee0fecba78fbd059d3ece237873309a518c60f68681042218c41634885910a22441a34631a672476c33d86631c2a2024a9d88cb02f61e143b997352af620bc318860f112222347d9918103e21e9cae2847500d21c3a8c0c1f507a63324adf46318cc654ec3b98785105e4ce4b9a8e1502f620248ed867b037e460496384750dfe463c81f88952b5e02da0f6c68104220b1c8ed81a703da45cc318912d837e5aa470a46318d0208448b981eb058e476c1fd86310d020844a52860f22e607ac0d3912d26a55716b9c8e14a57f4afc99b95c51de55296340821122e60b1c8ed81a703da07acb1f463183ba18c4b60822d059e0f64a52908aad83069c978903f016d58fe0df8e152c7e5aa60bd974f207e0cbca25517381a645cab1fc6632a761dcc3c2882f26725cd440481bf1c2a05ec8c7903f016e0c9c88e86ff112957deb7782c68e5f1cbc39c86b6ab7f027c6bc55a18a6a31e2abdc4212d81514e29f8c8ea35b0fec16a437587f606fc0d081a703da0dd4ba3519d8d1e245409c42c7858e2da28c0c5e128a621cc41a91809dbf198c1fd81bf28960b5c18587730ada491a350d73f28861a823f0c73304c60a42163c6810fc20b1a62bd2f319ed30f622a95409853069c0f592f1168740fc8dc47e1a1b603ac33082110cf61e247b087fb2e7e2d0c61e88db0fc2315c614861b21de153431d96a90a49315e97192092812429494b919d1f1130a633d8c28987b3d843c4867b2bee21cc614d60b0bbe3b7c8ec4b43a1b608443fd8f610f1203ac0d08fbd05a51fee7b090db0cc219ec0df856717c2166432084e509c64bc47d48fd108ea5b1a163c6810422315c163440198521e4463a42c7858e159c34082110cf60fec61e8681042219ec8d681f5252e06fc163865d0ace19043fd864707f65d3c20092510d621c2427496c701a656fa200c40128ae179c3048b430d1e273447b8b3316ce505458751ad837e0b1c32e8681042219ec2b386410ff6191c5f083fb03e202cc27486b10ee60aac8e392f329ba16f48d6957b024201acb6385e50bce182440c8b430d1e2704b1f8b328ff70b1c5f0865d0d02084433d83fb037e1fec0d481a1034e07b40f592f1207e034c59483df06163f3435986810ace56842ed85a308f646442558d78ab43182480793538ab635e262bc1a1035206fc1638be1034e40fc0f683fb03d64bc406983df06161acc7e6867b165219742b3974f1196182c2ae85db0b4646446bc4c3f8cd2566c346853f18e91fee16385670d02084433d83fb0ff630f630585bd0bbe1e143b9882e8ff70b1c34082110cf6568494b86692e9e1ffc3fd8c570d1a270479d8c3e8ff7159c3fd8c3d26a6177a61ec6690bce1a2c4e089cd1e7623dc61e55a18d0208440f882c717c219742b3867b07f606fc32080b309d21ac43b982ab238e4bcca6e85bd235a55ec090806b0ff62cd2abdc5670cf6046c89195b7060a0bc46e492510fa6515cabd85e4858f0b1c92ac6450c8e2d52919c1a7034240fc828517381ca4bc2828c1a107f64bc40c480d303ba18c405b490d854e4952402d0a922e63dba3fdc5e52b421772163d23311961a04108855d0ff620143fd8681042219ec1fd81f507aa0b1c00980e5121a3852163d05129ba1e143b98681042219ec3fd81f507a648cc41787e90d6e) (q (ReplayFast.packedGroup 6 0x3a4915577188e20934039576fae725a86bab871d1d612ca6594943f0bb5599e21b83f12ea6083415480b70cf63d6c594911caad707e4b7654bfa52e083471681cf2857068cb3c522b81ae03acba951938bc2177433c94091ec139e6bab8eb09cef098c7284e6daad63942729c83f2ccd394614c922b052138d614c82910daa38e2719d03f1f85347e84696311a3d38067c3919305a137ee7f785e498673914736826b1d7904065ea81011865004e00c801328865c026fbc67b04193536a5f8e849a6b3ac474a849f1a7d34ce7588d2b9d66127474a4d2987be50fca2d85de9a3f50ac0d64d1b9a6a34acb504d199a3e353469a8d1904ce346c2bf8d329a3334a42bf8d189a9b09cc1368e351bee38ca68fcdfb1c0234ac1348d4d0afe347a700ce791ca638026fdce511bf5394e2bf8e769ca3394c2bf8e50aedb47442ed576b80d2017c14c57698cf607d40d380992e0202bc6bc536b8022089427486b126d55d9e15383f124e23e1a0f2cc2f03ca2f42294c62d0c6e14a231ec63d287d5d9621d81ecaec7414481f5761841a10dc9ab4fd783863f5aba9c20d086e5c02ba6c223224a3d6aa2bc20d03d6515aba5cfa120ae1782ba3c293044a0262887c05f221d5ce646781ecad8304045584d359a5634d26e6c41707e241548118dcd1ed63da44159036a6270aac00d84e72d81373620b82a72706415400b93129b6b30bc5958db51b995c1e97987a2aa0311d4307872f2a021782b7bcf8d154a555c55c56eb85aa1b6c1675419831258a4a0c56cba85a1dd2b63cfaf238d5b0e3348abca87f50fc1ef56c1803638b405b4fef8ada50fc7f756b5834640fc1b8545d9f42223443c870128ba1782a23c737288d5ace0808bd2ad5312a424e8d56924f2cbc5b98927153d5a0eb9f8facaceb14ccaab563f901258fca0b4a4989a600e426d4a4394862922b29c3472c7f4f3c07b52318cf21dcc3c292312c3e246267ec62f19f958a60d581a31685580e84680f6abef1e9c67b4d0387ea340aaf2c7090dfa136aa52c8af2949188e311963698973214641924d189557162048405186556fe29f964eab5f197ca5554a599ee587aa3dc163274d51ae9f38b5ea7031e74b34537b8bea570a969c6792e0d4a8622b923381d21492915c6d50e8931961539682976f2edc29f8c64a32700f482351738a6a23e2895cfd1114141460e1937a9dbf15b43ba41ed83da52325a1cb4301ae006a092c125146d29c653e853314e13b5e15396529c1703ac6f2c7890a493686203941483db07b451a46d9a8161b6426a4d9f9bca28ba6b8c2d505a6010481f4d6faa7228f2163c66b28f507b616388b703d9353e15582d48ff735b46b887af1add0dd618492b086bf416c6178dd4858f1a0410881ed084a0b1c3fd81bf0cf2198c2b386412dde2f8445c83fb0d0215747e28edf0bce5b2c89683b506ea034c8b981cf2326143cb7597012dee5b1c2d296031c162064a2184b122560b6c6a78ed91dae2cf45958b1728d60d7a1bad6cb084a1fec0df86790cc6159c32096ef17c20fec70a8d9f02ee3684b7b97011bc60dd4154812b0bb6512c6a78699270212c42d14edf83da22e416387fb1f8a1a042ae842517c256bc3fd81bf0cf2198c2b386412dde2f841fd8e151b424a5c89683b51b3e3b546f1860902564e046a74da1884a19e40f580b3288a5ba4274895f2542471a163c68104225d5c0f68425058e4c5c45c86630cf206fc6d08fc52eb648cc153922b0dca4a5c8289173002238540208edea457046c969922aa62f1dcc90494dca5a710941fd973aa4671a3c4e688f703da0b1c59a83bb071244b48d08845252e06a41c18305281601a4b5e4da1917203ac86d82b91ec21a8497192090dca4a5c3d29233225a0ed472e975f0b9a3682163c681058e084263ad23110e90b1e0f68c752eae0b1a63ad1db0cf231d407291732af531d61fd81bf084a0a9c8088ce70cc63854a5288372c523972163c68103da0b1c21293170172034c072970101f231d429f92d298eb22e463a80e5084a56be069970101f2579298bc1ed0d0222e4163855d084a385498b81a72e714c5e0df83fb0cc6109470a94a51cba1e34b6e93170dca571429f95392b5e56fc3b184f71641571698b88b9165631d4adfc6e5037e0fec33184251c2a529498b8b752b5e39f478e835b1c5556beb6e86810c3606fc1fd8663084a3854a528e5d0cf251142df86410ada56bc26b96ff19521bec41b9130ab5f38542128f752e7151163ad9444a94b20ec4209735295620dc8e342c7a3b61094331867907f603ac86d87891ec2467c614855b10221b9415582c72c3e4d4a896d4a5225956862f2945b238e13a2896d12d1639529689694a4a97306ac0d1801aa94b2cb41cb8b0aa62f109433c83fb12be211494b93170352513e38f8386a6a717942f092ef0c7643ba0f6c1ed146948ae7168e1492ff10244e0897f13994276317909ca3031d8435b4fbd9f7a28da896d6b52d6520de1ec8836870f0bfc1c347758f0e1dd435b4b439686006a7dec5f5147d31cea27812298b7211c627c83f0d6d27e630596c6858f436c0ba919f07f606fc163455b8f123d847de82d6858f01ac2ad903f202107b63408211058e476c0f689f919f6436c7b088db1f7a48aa623c4c5099614924fcc1ed058e1f0e4048f608ab7467c86d80eb0cc2) (ReplayFast.packedGroup 6 0x1a041e684bf03ca165c304808d01262d0c00c89592ea5165e0f688d303ca12fc1e681ed0d0219642b38be52456157c2cc864109ca165cba987892541165e32c85990b8e436c2cb8e0a8b8f159c6a784cd013116663c491cc83cb07b446981e5252e12fc1e6856703da10dc1f886810b321824046809317ca0834a5f865d1cae07747d481771ae20aa498992f720060b3c35b827f28b222f42378847268916660f29297097e01d41e6856703da10dcbb283f10d0229a42b085990b8e179c3478be5041a271c32e8be112220264126838306fa211441f88470b8a0f64b83973511420b546f180b9185e04ca2e3c20d17c2026412684cd07060df431b8679107e211c1ec87a70ec1166694b89352c0e3fc410641e583da234c25f83cd2eca07b42148681117a07942f3860914d215842eb867b0b8e171410681c717c202640318db518fe166447c94dd0c8e1d8c73681011be23122736d64f15fd31fe03a8e15017246722ebc60917ca196c2b3843707e219042eb900f01325d8400a801700ca5bbcad045d7802200e401a936b09d216ac358931a83cb07b445e86812e725d941e684bf0f4e3f142ae865b1cda18dc33d820d1f6e02340f2974b1b6a175c0e7937d25da226c652905a8baf38547d482a9016d079633d87a71f8a196c0c785d71f5a4df4976889b194a2eac82d8c7f0c8e07927dbc5670cb6353c04c806100c601942f08db51bc65bf4a6e4de39136203ca77905a9b6b30bc6da8de29e4b427c8e588a09cdb159c32d8d4f117a133404c8e6d0bbe499438484b124a2168a736cbe50cb6159c32084cd1a9e10dc1f88e6d015e5c04b6384e89cdb159c32d8d4f01322f9421b83f12e8a39b425896671e4a5bb2736c65b0ace4bb42d18155113635c26a7c039006a169234ccd4f0f491336030806524c912fe1e681ed086e5d9434084cd0d324a5c25f87812d8a5074b148e6d108e5354684820c897f12fc7b08789283a58a473688472bee3f4234cc4cd0d0207b41e688d30ace10dc1f8922b1af2262c2af8609271e11349d28699238e36c67e8846f0e661362266c3cd03da5d94b9c8681099a234c1f88db10aba35e449a9771297d1d8632d973511421d847e84db18ac235e449a8db1208a39dc1c1824d297d39de32d883f108e5cd472888a106e60aac7e84db1801e52fa49ac1ab297d13361e681ed2eca5ce434084cd11a6310421b83f10aba35e482288bd0cb61e9c49a81cf204a58c43f080190552088c16683df1f9a228249ac65b0c12159c2d385a5113624d426d87331fa24944155911d0ec124d67d090e3053113360f688d3079a07b421b97652e720fc43408a690ac235e405c84cd1b625d840fc8aff126a2ac26d8cbe50ac235e42b3865b1b6208340e780d32dde4df440787ff08ba169485b84e927c6471a6d8c67b2ed21902266c00f044a39dc961870105210f36bb2973903da1a047db83cd0f1250747b09297086e48ac10690db2e8a4c5c16992e32832089c62744bf8cf2257c42284bf2c5239b225fc225283a557c86e43cd9f6e0f34b9c81ed0d0212fc6d884cd096e0234049922b2cce2d0c0fc90db0ade05d47d691929b6312fc7db83cd03da5d94b9c86812456186cac787810fa2507491c941b0132599cb9f90da9883003c11287e0897f3edc1e695b52eca07b4b9c8681245655ac25f84b309964b0c677822518823d8432f87891f12502431b84e526a636c4ba94c41a45610dc6208638aad71a040f68fb724565ce4ab54c41ad0608340d08c41002230a2b41c1f921b642347d6906300da4a22adacfb72e7207b4340922b0c3655aebab92caa9ab0f641558c4f0701394e2b68e529e4b19ec792541b896e01947d097469f6f07b44698fb6a2c345842ee4fb78d0215741e64f25834240fc59447e18fc24b0a6d8c1f92d063852620cc412e010f360f697390d025dbc6d883cc9cdb0e0c73683809cff3d8432f87891e9e1484348863b0c6e312c2f2883f108e1adc8ef8227258539b6182824d168537be11192688c7319e421b83f125860a6467782271f6e529412886391bf537967d08e6c9b63186c9158d79098e3792440c4b9110107661c183810e0207641ec83072e6a0b42625d0a91cd90f361e688d303d9220625d94d4879b5dbcb9c86810c3636c41e694bf049a06ac046847100e50f3634081ed079a5d847e281f915fe5b046ea43cd9b625dbcb9c81ed0d02186c2408be50bce10dc13283f10b8e17042e58881041a58c40d08def0066506c81f80af117a0f7c320889d20920f34aa88c4a9bdf1a040f697392eca5dbc5f28db1110208340d096310b96186c24085e7086e09941f888bd29b61ccc131829105860f7c1118c4b9f8a1a3c4e08f3b0f4e2d9c7e68c3b18961fc46f78f111e4a180473f4c3b97522c6c9728c3aa9b7536c9614c4196ea3102440c1d7216e034c1f8850f09d20aac44093169b635dbcb9c976503da1a0430d8be5086e35e404680931b624a5c106956b2e8a5af43319317060a56d4bad556b87e217340d196b52bd25af26d8d76f2e721a040f685e7085236c4bb081c703f23f1434789c11e7622f447c8645189523e67e296f71f8a23e457f4db1aede5ce4340861b03da35e404984d107e21734ab5975305520b5444d8fc51b622d9aab5cd79011a55aabbad21109a55dce76d8b06aedf07b4469976ea457)))) (q (q (ReplayFast.packedGroup 6 0x1b6211cc25f002607b421d814904b6087c15383f1079a1d3ca308fd506161abc7b587c10f8a3e1c16890212ed608e23a7c68103da5ce4009821f04be5d44106843b11a6408c383825b0292105c15383f10aba3dac7b48dcd0f42284cb9a961b121a092498b82d11b92554436c860920511b6623d845d257e2d1212fc1ed07e2004c12d82a7082e10ec0a4943f0cf607e412f9055023210dc283c2a707e2380221bc89d0ee6491a12fc1ed03f219ec1f8801304b60a9c20b843b029250fc10f8437288a0f34320825f0f82380212fcf6b113a097a21bc1ed0cf6004c12d84170876052410f81f503420f3418588d31ed50f3620b82a707e20f7a1afc0671f5d097e18594251f0d096e017898b033b1d8c8bf411d84a6408a009c1ed11a61a045f281ed06be0f340ce855d0026159c9d3938f0cb2485c08e954f0c8248ac0e7966e823b1574283850905a5004e1af86810aba1d3c0f683cd033a5ce40098123041a48acb1140138aba3d843c484370876004c08e92970352502c8c1825b2a3a01a4a61939704be50f212dc383232a39ba08ec437002615745f2843b04b604748c192af1cde132c8ac91950bc1096e0fc843b2ec248ac0d38c290db20b4c12d82311cde08b49718746918f191c3228c7a8c73159cad54419a8fe2b5a1afc19d06be07b4091918308320f3421d8fe30e9e18e46a688d30e3918e621d90092a3a530c31c486b8d9e4faa413c46f0dfa17823c9c62d21791a66737900909b50d7e0f688d306bd166686e869886bf1c743408be50e9e1e4c0f6843708760f340ce973907e2209c106835f0cc2436c915937f0b3221ac75884cd2ead21ae30484c709a2515429288f917e50d7e340819d03da10ec21b87930e9e209c1068075079a5ce41af80b9006646d49988065233a179c45e87a7118d0d7e21d8437104e08345f2886b0f4e3854baf85ad2c420194463860909a251545f9835f11f344ec16248c78bc25bcc5f9835f09a649bc438d6e72db921ae41383f110d621c42688bf3194e018c7598e8504de39aa438c67910e212f494285dd24ca1d1c317930728aa0772438cbf3194e0194266977490d719e4856925b0db200dc4af8ca917e5209e33d929703ea3cbc85680371c86430c74247e18b5a329c1a4479383da10ec0ce97390d0235e43a7922b1af23f147428d4d03ca3acc984933d2dfe58c23b0c67912bd1d3e0ce8acc8e4b136c26a86d3202d1b668da8e11215904760f5811c8c7310ec26b8f59272d175e90894fc823b04741f889f52616019c2c6932920be49c22cbc6af0e9d12fe16a87d30556559a1e6c19d013e07b434083cd11a6157a1e6c1ed11a607b421d819d2e721d345db8e851d660794566421f917a07b20f2c2791a7d07663048db0833b07940ce812282671a3c48a8132833b07940f581ed0d022f940ce805f086e5d941f881d9043e510c090903f1c6602ac167900304fe5cd4113c8470705087e1128033059e0b4c1ec837d049e1e14a6a41d983ca07ac33d868117ca067402f81ed086e5d941f8910f0126510c090903f1c6602ac1678f5b287e0b14a2d85df110217920cec1e503da5d943409739033a234c0ec812317ca159c1f8867b03f207ac10f8609271e515c2ee87dd0e12510ca05806b0eea38ca10fc21f1cee312c97741d982462f942b3843707e219ec0fc81eb03b218242ee945700d6510ca058e33207e411c1678f5b058a060c44d945b0b5212bc11341d983d619ec5f2843707e2087c1138e7703b1089e0f581f9086e0fc49618299044a089c12790470db1087e6f283cd25dd06760f281ed2eca5ce4340819d07e22f9410f8781283a12fc2cb863903f2175c3a0976b19de38cc0c396788c7331cc10645d787e2087c3c08be5097e165ca0e96c5288638cc034976b24fe38d41c18cf70fc912fe10f84bf0c361d044848793053112fe4fa821f0f02507446383f1024619eca218e3300d65dac2f085dd0e5a0c5e2b6884a843f048c10f831707e206a4a21940b097e1e9c3c48cf71c6601a4bb5927f07061cf43f244bf835219ec4af884523420e0c1ec80692cf63f0a10fc317097e087c10644bf83521e24a0e855f1cfd0c5e0918317188227d45f2843707e219ec0fc9443030a12fc44085d71ec237bc7e692e324a2512c2f2903f1fde1cf4bb545d78cf610dc1f88b750c720a44399873d044652946fd44bf897e3d846f794090e4a486a25fc67b16ea0a6414887330e7a088c7f794a50bbd0c5e30d84be833b07b44698681033a07940f69765062e048c5f2843707e207e40d4855d2816411c2eb87330e7a1b66a6a90032e6a0b522ebd40b288610dc1f8976b29b611bc81f8fc320065cd218bc1e5024607b4bb2819d188207944fa868117ca10dcb9c83f10cf607e45d490470aba3f142eb85e711021a3ca6d89c3138a1c44399873d122623c445e97451fde2d9c2f28c3b103221ac43883170fe2547c54b45d7a886310421b83f10db201ac3f0903f044634a22cbc06703d6401499483710f960a620cec1ed11a65ce4340861b03ca5d940f683f10b5e29a42b084bf069e3f8c70e819d043e0834823867b2e8a312c2f085dd107e211c317973511425084824421f83f2048a0cec265056a0074112811d25860a4472181df0e021d1435c821f033a24e225fcde513ea17841e6c82705321bf472841e583da) (q (ReplayFast.packedGroup 6 0x25844ce89730d1e179cbab861d0ace196c63f912d1622169c59182fd0fd6226c18f46a187220eea067c42501b6033c09e9700821b0ffc33d81c103ee004c086895f18fe4a5ca05920b20ba34b43508e148d4b07dc0f644018722493479a83e520290bde58e881f167d0b86578924d15bd04360868a34833329f452d879115010436ba8810d0026066417b940b20ba1a0445c855d1b2a2d4c0618ae683332cd43408013021a066446580f90d0215743d38eb70d4a0b84323840085c330fcb5194e51382306460283bd12b60b82352cc79191e140460e419990aa048c0ef85af114622fc4198b750aba39ac75d89f51c3a0d6c3528a0712420662086c10d146906261f28a26821b5d440868013031222e417b46c3960e0e4457b42f7966a0bdc341c64716a50bde17b8601ad462da217bcc1d181a306c135c81f29090626465810c828f139ca7a410d802616bc340855d291a06fc3df814711b64b045ba86e50cc606245388dd51cd61a0c24089f904d63a8c4c88f93021a36d4856970104ca2ca430096dd1f7a3a547588d6f11061b0c6ca410d8b5e06fc372866313f212041358999120a39ac0ef8d3f218e390c0868883007a0bdc43884d4821b385408688772e1a5372341c681293e36c475896ef0c35062600987bf0d0252340a388db0cc61b945ba92c1037e15747e281890902275403a8db5215a5c0413289f916525b7434180b9039e220c2698cad1c8638148ce8e951cb63722594c66307fe19ec0df85672dde182432080b516511a0e70a82651b6a198c1ff81bf2dba418c34184d1216e02d498c832705251a0e24084d3195a390c7358ea30d063a524fcc67b08de17442ec86411cba1d6c3d249d58cc61b9433d81bf1af2275444184d52dba159c8a896cc9107173444190b693ab19ec2e885d90c82220e9078e5c83131a046d896ef0c3639e20a3c1890c1e1a042ae88b71106051c5388dd71f4251744fc84d326b65b720a3c681116e06244418db50cc60ffc3d3867b0382183c24088550aba004c7e289d5278e4cc407882650e8602bc32085672c1a134c7d0814693ab3f1434088b70312220c6da87a703be12042ae85af1c2a27544fc810d9baa3adc6ca8ea31cd609ac02b80a505ba04344c949f98c1e51747978283253e134c44a85a12db92756340855d03123f143d3848110aa3e8425884bd08e2025c13281479baa3adc7358e951d66015437982dd0d7e051a441c6810c1e15744418a711bae3e84a2e84da9107183c340855d0b5e3f146bc88831bca5b72441c4d509ba3e844478879110627520c4c681291a084460086810aba004c68c88b707fe198c6e6809f1b6a026400a8017278e0184b808e1513f218c479281891012539c1468c26890f3c3c78f84871e01309e3d38ea31d6e3a547598487184d373645b8d190d0215746e68d791bc637960e7935a9bc71a042ae8d790cc60ffc45b8c012c1a1e9c75b9505184d37363d38c010d0215746eb8d3f1d463adca2e8c27092a3aca68ccc011f4237346eb8d191b6a5b3a68cc66307fe1e9c60086810aba004c6bc93c7039e11ec7ed935b0d5653ccb06905b2de25374a9d8c811d62221c9fe80411a32544a6ebc7a70d0215746ea8e6b1d6e0b7452d4dcd8dca5a2c0d391969b97463c70a4dc9a33a04e4b139470808308ec020803d1c2936d6019975c9b6344b4b9b4d71a0d6584a318c87b0c6109c625082709a9f0a4c70982989a53517c9c14ca9a87e563263fc1a9108a5ba263dcf6b288a483cb0d419d805e0674a8b4c73947e4b945164c578dfe176a624c3f105fe16348e3903f0356316c8df4c41a60a1f82618c22319de30c414980632946034cba64c3b90be3c9a618c03521164c42617c2ab225530a601c846097ff13346a7809697fb191cb3a4beb8f22568a5f1c83f28752f4e7f68be305a1004e0098a3494d3375c0978d40931721ac3a24317862e178249ad6b31861245642592511fe9242641387468e9f1cdc35b446d8df211b2283cb23079b2d9c9268b6884d739ac81e8ea284bf36f46ec826b1b95096e155914e843f105480140698cf222bc2f2401383da004c153868100d21e247c38d09043e03a420b82a707e22f94915820d2e4a0f7a10fc06903da004c15386812e721e24684841707e20b447c380e908762f949158149041a046c0f5867b287e448c7eb942d11a6087a11ccbfd17d62ffa10fc2a71ec2197ca1e86df102e315c9d386b7100a026497794ef04960a62034c1ed0026096c15383f1082e01a480186810876052411c825f28c2087c176824727325d9a10fc68103da004c034825b054e0fc420b900304be087c11c843b2bc21f043e487c519c63e1c16894470dc240849ec934900d652f473792bf1591097e20b83f120aa408cb0d8253297d087e34081ed2e72004c10f806904b60a9c1f88417200608e4106843b0aba3f14331825f079a226cb9a8255044e5784a2286fb216e3b6c3a743cd83da1a0415383f1082e400c11c820d04be3e1c9cc82ed15623cf45b4425fa046094c7a84239887607e494b81a90a0e5cd4113c255044d01a60f688d3002607b421d814904be08e482a8fd5082e096c15393991f0e0fc416782c51f9a5784a30976704fe092c14080692dd65ce4ba88681041a1574b5e83cd0c1223e676d8b668e9f31dc6488bd30db3191c4d943cdaea2) (ReplayFast.packedGroup 6 0x30e657393791669183e5778cbb153515662598f1f13823cec5cd881925561e3479f909901f24f140c789cd11ee3c940868681054e3f047d383d307963c9c61c8f3d01be396c7b28f012e6a1564237860f0bc130e62b68c389e7b2cd454a8b23278257b2793c68111b53c962598f251ae22da4467810d09663c9400986470cd61a344e089c711e63cec5b2850715ce2d9ca00876924da2b32792cb6917d23c7c4e0810d138e23cc4e18913119e105ca1482a71e763cfc84c93c50252080c5cd864705b63c9465d8a9b153a1da440f926d151a50045424f25973620640c782e1150e577456e896d2a3e05a40b288e49e3f19ac3238f0f97d21a32259c8d30f7e232c2594f019e7e3ceca1493ad05d2053413f8e5f0c1e18f273cc3e712fd12ce5b4810d11a619ac32386811cf23c0479d84b30a0d3c064ba89c10d162d9c59a975728465bbc5884e7f94da2c8a73cc8d323f539de3cc93949cdb10249bc4ca9848e250417982af2362211c3d0463d9e763cfc9e293ad031e47aa319c41b207513f62d693ba89bf095c179406987fe198c2118679037e0a9c06f8f650c663b5c3b98e5b1cda32a431e8e150ec6226cb0f84df09d25cec91b84fd1232005408886b3087a3eb4177962d2a9201a4992814c9cdb0fec15380df2dd5396e15395de8b0f161c70a4e3394b64f520bec17d02ee384e0888115003538467088111022a51ca708c2f325d20924a394e0b8eda52aa700c1bf07fe106c17f83df055a20ac331825504a652ac9738dcb231e1ddc9114c758eda5372350c0df181912ce79d8b9b10324aac3c68f3f278a063c84c80f9275a106c35093ed04a6091ca1492e907720f3c8c7942b019a0774317862d213a179430d84bb09660532350c41b0cba3cfc79d9429275a0f3c15682531f521a840ee487588064de2319c3fd08460a9c8d38c750c6600bca8b876301b63ce44508875045e20043ce4c7588460a9c9188f971e72036c1178c748463106c15387610f3e0ff49fb81152c3a3b5c8018305046137ee479926c97af14cc3b4926c97872f0c9728bd69be306ac0d193d1003537be828801a914b19a434388a4821b04345a94de58a6a28d26f1caf10bea2ba26ebd0a92989373679d85069b932aec2fc8aac981f3adcb1a8dd4902b20540c093a08a5f14bc5a24231a5165cd416a82d3055640fc11886b6973f2e7c65d8c0e9b6305e40c0801a863f45842ed410d821a0c7c4698be89af74b9c87f4d6f952a32ec573431f9ade04344698647063e2bfa5a7d147169e17d45a34d718a6614d451e4d6f917a0432540c87715c904060808a809a33010c7924cf5811a5dc23b3c3fb0ecd0966239825899831964b7d4cad87f2435a63fc6db2d2d16263338588848b10ec9cb405980b209125dbd0bb1ae129ae5db8a6a94e33f14538433b86764c6241bc3f5106d31e62f49624939310a44e44c3f87b24e6a2c6c4150b19309e36796ae981b0ff47ce4c0580262d82600c4b12da104ee02f813a977f0a9c4a04b29a24e59da55bc2832ab9296e20d8ab6940f106c67a406780ce440a4fcc03b1981275616d8d7a8b1319142c4495f880e409a4a8c6692b3d091637b824490e31084b19486f87da4b22428c3fd0efe22822cac64510dd09ee2028409080e2efa0f6c16326e5054eafa8a82821b2d4c086852f168a2d4c4288681042221c459a810d10a2257cae286470a6a12042d78be915fe2ac45b38b69037a19ac44b91fb0cc60ffc0f68ae707ca0a7c43b840120f625d44bb897b2eae5b2479d896b12aa25844a896ef1e62426495594e902a62c4408182dd10c221740cd827b21022b344808741012a00046a141ed87fe1a043bf80df2e9e07b470a82d305aa2c4490b859505560f8c04a81d92eae41ea4afc10d11722fa2428c85116a522fe32483e72b8521464288871821a232c5f448518c8e043429a867b03822cd45f48aff146a2d9c20281f7152a187445c83fd0efe2da442897570ace196c9e1864116221a941cb971705a9214628192e507360e5c5918acd162206a44284833953e32ec579410d821a2bfa0f6c68103da037cba7877f2b0e3852350d42b01990436350810d0d06232c18f410d8d061a8459a810d156221c445f8833162121c61f19554906719ac34689cd11ee21dc573866b0d1a273447b81ed0efe20ccafc8b6690a31dfc17f972d04460e941ea82ab10a20e0442392e6906720cc4388acc917f1a8418f487181be48e2350cb53117e2cd443884070cd6191c34689c11e7e079c45b818f0c8e1a344e688f7160e50543508af49243054447246a18c8e1a344e688f70d42211420f964d237d1a86583868d139a23dc3508af6917f2cd443888b70cd6191c34689cd11ee21dc20389c11e7e079c0c788bf15e250541dd8add07120e449a88ade917f191c335868d139a23dc0f6840716ce29bca0a95f907762a545888acd0712037cba248a3939a23dc43b4871821a2ac2352c2a9055613a2086cb531146191c43886a5021a2cd458496a315b5228e32388710d4a043459a8b690cd21a34441c9cd11ee2b9c43bc40526f121c65a98647021a2cd4419ca9516d20f9ca72431f96ca555c5b4410d821a0c7c5a9410d821a523218fc10d166a0c7c57f861d952a46cc573431f821a2cd40678aff080a0ff432388b7152a0f9c4d684312a9625d44bb897d02c6))) (q (ReplayFast.packedGroup 6 0x1e1486442d588b2262c1a982d5090d11661fe8fed1a320b4c44d9735284e116216ac2d5053a0f6415587a320b6226cb9a907f029a019423e87e9107e415c6078aa485ab0ff416a82cf11362edc83f814d00ca397c8198c0f2ee5121ea88813f100a0aac3d1906b090d20161fe82d5059e1dcc72f87a3181e2bfa1a9cb3115222d445568afb07ce19c4b91430786a61b2434e830688f30ff423c4307833a0ff41538bd3119a1a5434f820b08420c1c35986ab100a58c472c8fc92a221c0437d8f6e900b0a9c210944b07fa2f4c7b282cf26660464402843702be448c01b82250e9a5442183c421033a0ff41538bd3060e58c472c847b20965442364cb3115222d443648a30860f0a9ca2583fd1eca5bac3b9973521ce0c1c8a843538d3a0d4a825c74d0e8a11e63c2968086a70ff4466914706a61d3438086fb05e650d41538bd30d3e04f41678f5b0516417a1a9d14703fe0ff41538bd3119a195434a869f06a602e409e814527ee42f4a88910286a70ff41538bd31eca0b3ca8b917f22c20d4c20d8f5327ee4fbc402910e86a7545c1a9822d20bd0d4e35886b306a642f423c8e1286a7443c04e914f00c2412c1a9517faa2e0ff415382cf1eb608948a893f721ae384a8a8c3b520bf44b482f514787fa0a9c5e988cd228e1e143b987450f4245428b0c3b90c660eda8a8c1ff07fa1a7c8a880b9027a05149fb82f3220642a4a885151854e0b3c8a7814d20fe443a8a7c13f1cbe0bca8a3c3fd054e2f4c1fe8f65017207fc34f813d028a4fdc88185311a6944aeb0a90bc86a70edc8878e5f12360d4c596510faa222d12881cb3115222d445568a6d163d437629885371461435e153841b2ea941ae8358afea18f14dc51a50c3a9965324b1c4479802e5d6c23c50bd8e0a42ee85482f29b372e141cd8ad89587137437f84d495832be4583839b15810e6656189c91b360e6459f509f96462cd41c88b66a0932be458484092091420623784d8a0d71e445b44af595f22c1c5848af528262c0a81fcaf9207e2c1a57bc00f024d2a9657c8aa515122c1c5848af707ce57d41ac89748d871b0c57c505f9d023a1427a8d8ea0ab06dc91d504995f228a49148a88a08b411406180c1150d411651080c9144d40fe1cb8af49daf07fc55243fb837e0fec76b503d83f62a8a81dc1fb1571248655293c512424262814c1ff15711b26204922886371b2418d40ad815a03c27dfd3c310261d641a282c51f7d409e32d881327a940968c781dc915b24dc50e88aca0470f94810c5332aa919be20f866ea02b0e9499a500fa8ea395a802c67d116a1e6c08b969d06f61b92337c3fd0cdd3fd621289e70dc919be17f91c70cdd3fc61fa8d0481cb004400780e51b953fbe0348b6094af0bfc0bf8e5720c20e946564a47948e32ec52b466f85fe107c1d2866e977f0bfc4098bbf069508be111822e977f06040bc9389021e1b92117c3f51a0a0aa420f82ff0382471c117822d1b6e4e2472e944f0dc919be3378cc8921b24348918bbe9fd3037c1d282231eb6422c154918f011209349444de585fe10740e0944b05520fd48e38de483930ec40e44587817213bc2c343c787c6085c15d83c706393f8e478918a9f9b0bfc1d2921327122e6239fc3ab048e1cfc7f489412e224ffa1e2c3c5057d3f16aee95e9180601b483693729f73091c9c994668393088cba681c9069137961d3880923864f3c4189389237d08fe410823e9adf022c0a64c89a022338a43ac667191118064ba9378880714e434742f78172372a034c06916a504367dc868e819f2b9451992d7152501a60678de5021a033c17b840300d114be43a8a2c880728d42808b6480d3100c067868100d22cd40fc96a688070bdc08680cf0c8e100cb518a410a022e0a201c0cf00d2004c59a81f91add0bde067840284d71a04b53410d9172191c135860104d6043406780130c8e2b7c5799485103e232c578426b821a191c4698b1d168210344d088cb05ed04360678647021a4b4c13586010807004c573426b80d24a5c07c810d25a6033c00988d3145e2d04570959b01864b42067c0cf0a5a01a40868421022e4d5c0d381a103ee07f494b8be9166a14bc5918a95080609ac5738bef07223c7e4658b6684d70a9c9458f1f2705033e135806903ee07f40678fa69f7b2a1cafa8ade9f4f2cd45738b6506bb24a454a40cf821a01a42108117252e07f40fb9357031e06840d38fa7054e033c9c182ef1eb608f47de8b2306ba2c427dec0691f6f07f459a4fa78c8e2cd47d38d6e84d701a4086811703fa4a5c45c8b35119609aa6b7c64716d24b546b7426b8c8e2da4591826b16cd3e9e1538fa725164e0c177878d1eb608f4a6c8b1b06ba2cba7cec1c1252e06a47cbc58d05c6569a7a8c7c129553cf6114829a9e4b0ea495c4f1f812a0532780d28b181912ce9bc8aa280d32ac4034868109660842537cb3f2b9e2bc2259c8bd096501a62598a6f117a2fa403486470cd61a344e688f7166a573c5734231819a372a034c647096629bc5f4866b0d1a270c4ce88bd021a1a041188069041d396e59e8b81165657d454d4a6f917212ca2accaf119762a72259c6811e4a084479284b30cd6191c086855916822e0c2998bf128fa273407c88f72b9e2bcc9fb82a7165e514458d8a6f153e037c7ad89bb15b115662598f1f139a23dc2098f250ab2) (q (ReplayFast.packedGroup 6 0x2bfa113c67108120ff451f8a290f224ab43d4972323ce285c50d8389072e0e441de818f134e25745158a2d05be3d2411190ed05fe08f407c8345146e0d0c1be87eb1136192c0b1817507aa3d5c16b8b611c5a33d486e9731146102ee05d9049033b28d4b828a9481770b545b48095017603ee0ff8ab081df077c20487a91512193c49295ed2ca225d40638f3f124102ee05d838901f640fc36180ef05fe4a241558cc9049e4b9a07dc6712e460f9c54a40ef871240fc36182ff24d502ee3d48afe80032d944668b5301de0b3c0008b3503f62ac45b3865507fa22ec0df81fb01760a9c8b08a350a6e102407d83bb12ea3cfc79d93c524e62e6c0c78b611032207cb428b2308363d4c1139003262e1adc34f869d2dfe2eaa07dc39b13920e4440240bb85b60ff415a8b85157a290456c8d9b2bf21c640de84070a6e25dc4bd897911e623c493687bb0e2a21b43b286ef0f2a27a44f789d11132206c3ed8b2f1ea62c6c1f188e7054a03ec05d88f481df2d9446680ef03f622ec0ce8b3316ba2abc5ad943905f22c8450f83912a31067607782cf166a0f4c0fd819d0d3e0f5c5b390c70d3a0a9c1fe909f06ca0c2a1ebd43915610f4e1fe88bb033a0a9c5a08b85148214dc34f869d06160d941cb8391163618cc59743658e220eec742897b051623cc7c28ce486173ac4759905310ba21a444d8ebb1d0a416c1b2906485f350e45cd881f16410b3e45d820503fe233417c82cf167a2e0c54d8ab915aa2e041cd95ed12ea3cec7e08b9b103e2caa17cc8cd03fe081445d82cf17062ae45c0943916561fd472d42cf840a03be5a98001854e22ec16a88cd0caa1a5434f869d0002082c0e0842101de116417c82cf267a405c17842cf854e0ff439982cf1316226c229847c85f31164153820b03821084a2583fd07a61d1c8b0933d202e1acc35886fd15861bfc17c936103d6046408d85e1070613a418587e110260f6a1e9c2a703821084a2583fd0e660b3c3b997350fca50b480187e707a606dc21b801110e10f4e26a85db01264c54abd42cf854e33947b2803d05020b3a077c2a7041607041fe83d701de45841e9889b218e23e223ec7730f0a0a9c1fe973521ce15a4a16904087a70ff445083d32c1a484416b43d388a64f0c2cd907723ba0b4a1a9d3471bf903be15381c10842512c1fe84791316114c07784db06a60f4c438801902be10da1e9c2a703821084a2583fd285e1acc9998c7b2246057c32040ef854e262c229842103820ff47e483d3054e262c1fe88a11eca3f442cd84e701dd0f5e105842103820a9c1fe84d309ba01941eb85ad22c24aec65382d7113631042d486a51db614dc5178a41144204944e4847c8d4b2cfc5c28a9d147e2724b1543d788420a9c1fe80931f920d4c1e9c1b72e6a50b44384353854e3d941689551059f411c17740018d3a1a7c34a82a711760b5446683fd0caa07fc00082cf08b20d4c9a184530d4a1ccc1eb83d30ec65cd401785690c821e8c2c743d7a85e0f5a352c747267a405c35882f302220454ae884e9220e006a2c7c50f02990f5e15383fd11423d941688fd10b1e04f414092f307ae0bba1a9c45907fa0b3c26a8ac30e8e1a94a1a83d30ee60d4c5588b6916ce2c8c07c93268d4b13540db83fd1eca02e409e93f715622cd454a8e7f16d111661fe87850da222821a9c353029a0bcc03892f92eb64a2a1e9c2a71eca0b4409e943686a7587400783d2859f04fc0a280951eca21ac99e91f705e5000615383fd06a6116416780011316114c1e991610d4a2d9c3648ebd1d8e3a243d888671d8a226c764498b87fa4d0cb0696ea800312c409482a709020ff41328479268615d422983d30d4a50d45b386c91d7a350c76380010f6224047628fcf113617f476485af10b2213476546c98f6a1ecc7668ec11136218c76843d3854e0f5cb0e912713510b3e15383fd1492136c09f8145012a022c63493f71eca0b3c93791612706226c1e9834702c62cd454a8b69213e11f6327892488b30ff426984dd027e051404a93f720aa3d921a9c2a707fa11641a984b108fa1b2456b8eb319da07948b08e848d930a9c1fe8eb313161e34364498b8e322a1456c8ac715420f9c338939f10d227241c88d0b100b18cc562447d89620a9c1fe8479268611f459f8b85153a2aeca1c8b2d263a29b45bc80b90ace3d94a8b814d0f47044421b447d88fa1b2682c905a88fb1c1423e46a58e0a1e840db875b0b36228223ecced20a6163c9798fd086a7116415383fd1492136c09f8145012a022c634835288b30a9c1fe84d309ba019409f8145012a02449808353a7ee3d94167926f22c24e0c44d83d31db60d1c59f8b85153a2b5c59681630c9e0e3c492430796822a7cb828a4085ab0c1c466869f0d3a0b5486e86c920923ac41a984590e2e17c47598b6111da438c36994ef0b3d116659f8a9d2e0a28fa1a9cd2b1d2a116437f84851d450b5634e869f060e07fc1a9853105aa1aac23e80db028a117469a44879dfe3c5c24f8d6c88fb1aac0ff869d0d3e1a5446683fd0caa11f45e9845d0552003c01c969088fb14c41fe847d0e9a1c0437d86ff090e04fc147828d0112023c6079745059e1a94bb18af4890f3ac4ac18ef30926355a23ec5311a650b560ff83530d3a1a7c46683fd0caa0b540a28d3517a643f4617921488b323341fe874523be) (ReplayFast.packedGroup 6 0x25f44b983c10c8a320a1e0d7572be2284464688b919210efe9e18e570ec602e47ae8c1a815b01a45b086671392190c92a80690d02185c5b085ef0cce0fe40e095211fc227044e189cd07820efc1f28f3b134e23dc5728ae924e60eec2b28af307120e44353858715be0bfc6968d970ff202b2321d3c32d7e395c3b180b91eba2b943218ade93932bc45ad83e50c8e56724d4c8771f79190e29a9528877b0e3c1de43e1904a2682183caff13521eb418383e114561f0c5198d710c8e555c45b8a4087c322dc18383fd13520f8458d95e32b7e19143b185bd16250f862148b690f5a1a04af195bf0c861d8c38a4307935222dc1838a41144e19a41f29722860f0c1c1f08b1a860f20244e4830710df199c5b0430787f210a4437876327864bd4a6e8ba92bc60c1c5ae486f880a56fc57983e5053e3d74437949b01722a7c3228e5716e5272640483f900d222dc97a87632b7e2da21a1c22307ea0d0c66481630fd616221f0c53f0cd2578c66f97230c8a1d8c1f083e50b7a302a4d4c8cb16c92676324966a931746f48f0495d8a4a400422a96da922324444adc95b2d52121a4adc497094612946ad49219ada3b842488d609223543c6b548f98086117247ac01115ed239e048808b003522c60aa9038915b22c432f88ad2caa088c3c485551cc20ff493082a901c63d947b096df2e7e472c09387ba9163599410748adae06083a44cc1c12896226415492f09133058408781f49087485c07b82d105a60f54421486d81b63b92421c13d03e9192ea7692852e69094610183fd04460eb4ba2926901b6192c18082508c970eb4ba28223199249ac400881105561adc0a2933b25110946128818489df13bc6c74251a786204cba28cc925160c0c044973504a24a22162c3fd10264f0c1a28763005e0b122bcc3e72e4513be3258e8f1d020eec27785792569203e3bf972d05560f54a68877f2472088c1d280db1a06449407b92e7049e40520c1c00f030520167b490b08463341494b813d022e4dd20d5c1ab034608c23fac3f924191fbe08892e88fcb414406c47db87460bfca5d8747267a1bf4af447d987f2204c9e195250f7a045c27f47bd8152537c3ce44ff8c7a1b941fc8e5d05e627b427f421f843e1ada3ddc0950a9e053217cc3a305fe0fcc40993c32b524f3c0548155273a0be4179447d8cbe296c1d2847d0c3a53aa3dcc67b28211ea62718fd08f2b1e54a4347a390264e3a3cac65f1026060422b91d28ef3045c123894128ce5a743b9c2af1ee11d9632f94eb2b5e20443cf8e368d4b0e9c3524715aa76236a30ec42310221872364c67d0ee21e0c23e8e370f3a226c73146c387124dba360c5250a4e115c272801a8d4b202417f88311c6518f631e87710f064e04b0f864f90025c2231ec65f29d6341cad788110f3e59a2314c80f1879187640084e70f3a3c8ca95825525cd14dea5981e689ff5494211865f2a560bd417983d907ba092c83a8fd10ad2410c97a85ab11620f0a273c8af2a5636da23ec7710f0636da23bc7832b5d0aee14f88771ffe0aea229c62d03e910de36d8bbe80830ffc331929900810f6e0b1892487af0f641e9c30326650ef620489ce8757226c9b643658c5218f21aec9090e990d5e1ec971c86170bfc1fe88431b6e4b9c92742f98222006a065c8e101950bde153842307fa4fdc09e81152ba23d94b7590032e6a1e7412a969e85bf0e5ca3c42d78aca17ac49642d5ad822bfa167c82516590afe3368b6081932a540648ae6857b4a443ec8b66854b2c8c4128b6085472a344128a9884ef2bc440e8aea844f2a7440e8a98843f106c12383ab106250ea10dc38f165906769e78158827310248bc4135a25611da081ccbb12461024afd8bee81ff508c55d400196c6234400040fb9a021e4445640ef854e0fcc86b821f04aa094c71697351f0d031e4f3944a80032d8c46a8000817b1e4457f400180022d9405e80c715c222ec5998af90ef22a3c14f8b4103f62aac3f78205145d031e46680bd018e2bf42028ae507ca2d6c43b897501de256c79d829f0f220d5c93992ad2d122c845ab9355155d03be45d8b5c818f02f40638adb0c3a02f406388bb15b62bcc1028a27251a40f2063c35d017a1da41028a35248a2bfa05ecb35119a22ec05e8b53040a07ec16d80c715e62e1455e8a410ed20f94ae78537018625dc4bd8955133a244447982bf09fe04d409c87bd24da1ee415180ff0435031e0fd8ab115ce031c204876926f225d44bb8f3f1e7625549e2909925562e6c0c780f90f1a206440f8b2308363d9ca03825328524fb4974829d07720bdc9ed40c794de2bc451f897512ee25ec3b4853701863cfc79d8955133a244447987bd057a13fc09c93c517361ba436084a104ee489c87d40bd9f4e2d4a05dc64f2999003620494648003000405d80ef119a2b5459e8b0516b22e0445d95f9170625d479f800d1536081451e900b207500365828b81167a2b54afc89751e761014939897712263cfc1cd97052ca2590451e80c7017a40a49e2909917360544081881f001903be07780011176081457f82a516d24a3451a40ef966a233405d800116a622ec077822701f60672113c0ef16d21ea4338972307ce2a741cd8a8481df2c248248ac1025203bc76b40bb96ca23345a9800111762cd405d8227054b07ec5584227817608145b48227251a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19145c444b38d021f0c45684b28f87004c49e84b3adca12ca213c681042206ae0df83f926c622e432f877d0aaa4e4445680e12b66472c8e68527065e18ec27284e326d2372cad7842708e2211c0d585e4817b2d8405e8aff166a01a43e188b70ecf2b9c3b38b68927b292c5c58c1517790f063c4953e844f089c5da40bd815a2bfc05e83c123f5190e29c8bc887832ac4335893d0782190c5ab8b7716722de45f889cd11ee0eecafc839115a23fa459343c187ee01a4ad980df078124f6558893d16c126a63228fe107ca2baa49ecb352dde103c3359757127a25f44b9899fac222d7a49ed37915cd0f063c483c08967101425948a58c92101c335853329e10c2e18591be914756ec10846878d0e548a44cc733011a135a421c847049e57a2321c0e3085f1e24321440187ca191483d40bd8f7e02b60568401017a07f457c40bd885e210c20088cf117a28a45848b05160e19a429f81f91512192496b868d15b627046028f3b017a26f23fac2ff07461fd2421c8d3085d10d63248434880310045884837ae26370c72e44358a7e10d2307c63b0c1d189e11594948803100445e842e8c1f196492185aa8be7179c9c68cbc8b3339bc69b8f75194d12fe3078b5888ab2a6c96d8aee885f02b459a43078bde0c1a200c0ad080210bc0fe81f7151d10be20080ad03be3e3459a81f9144219a446988cf15362a74adf95e70a7e1d8c50e93c312e64a6c54b4425971e2c72200c401015a3eda200c42500d219245a98a3516d22d8429a84110802268440e8f1e884b1924056842516d219a43be88d311964f0c5338c5928e24b6ca8d8c11103a3012212c64916d2100638e955716c90efe2f48b728463115c22a9718845f17bc40e88a48393232c58c40ad815a2c42089c3f9077d043e08993dc815b2bfc056810f039108b629988a324b9043e0fb810f1529089e2f78a98821f12fc1138405021e01a4116822f04610bee65d8aea845f07041fc8d2d00d221546a98401045e0aa45df422d80d208b41de866716ae2c9c5bb853328da57d2116c0690c92215420285e70bde25146a98b57164e14ccafa954b29e225dc0b1899e821f043c85a822c846321bc4ce410f87f2089c32f83e70c9206ec21284050852070449e810f0b322674313823122de10bc05c897512ee25f4489895512e63ccc34781630a5a2b9c14f896b05f60f7cb8f93748b87197c2f94599927a0f9c32481c710aa17e44d489771226073405c85e72eae2d144098cc0897f22e411342bd83ee2a52118c8550852427a116c3e70c9210144378fe0844f2154214868111b6215411381f729a208b40348ba91aa60af41188a9e857b2154a6880691aa607dc5d4840504622dec33388bf0722366c4078b2e8463546c40e8fee845b089c3bf886d29a207dc1fc88550d02038c32f8f612caa155493091cd0a4a149c91c8fd91002210c9a385c3066e0f54155863b0d6e22643958617097e246a113c22d0462273c334822d046201a442a8fef057a17bc50f822711ee191c540422790aa546c0fb8226846310041188a6c880301a442a85ef28de46cc5ab42318cd20ef2116c55503ee1df454a93c30cbe0fe45b4864910aa10041188d53106e08b2200c669080a267442a85f51bc61004592422d84ee546a0e4c9ef0391043e7b080e30f1248e41168811116e22e433e8425127a52941db810f1cb908b6071954e821f038c3c483f919e208b492f859905521c1408749ef916e2d9a2f9c8132786159c1e18f9a880717cc201493d884a4a5c3b09177108a06a41c383a50e3d0ef6202899c839302b4340842913de3c7c3c881f703920ef23c8c65f0f121c521dec40500d22d745bd8a9f1706191c299866729e1072678f89ef03ee072454e86690f8637940348a9305462a6c54c86470a661e4449e88a50ec617a49e18a96839319a41f39723170219a41f397230c921f0c6f2880900d22cac5bb8b8f077a285c56a8913039127be4f78b6894db2d748d98af29437232c5c249ef93de286c0fb8669175e0cacb914a1b93de19a41f3972316c927be4f788cb03ee2ec24f7c669119627a43be93c3080a5d5c4ce49e995e246cc5ad49cf83ee2a7a2b5c80d0ad605e44429148821f5c0497885e50ade043a4e4c1632a9520de43b897d12e628445af85e916c11d9e43b89750d4f3cec325d5e716c90efe409936311b502b657f80ad16210d0e33d83ff03821a247fe95252e3502b60568a34831310140c48669148106260c48fe0860f20744d140e58a7e2eba056c0ad00260c1c21486812a620d0c072855d14e2236c33e83bf0ab7185c6a98eb081cb039433183f903821e247b080eb21b633ecb328715100220449608175106e0ce41a087670cfa44c42ad8b7526550d0ea988c050cce004c45c94d10c962d7c63c89c106863cec15e8b848c971dfc0758643a1b60f0691c954e877f03941fc81c110264f0c87691372d7e395cba792c1064a0d2c1db80d32a2a0c0c7ba864a8687534420289c1139a3cec47b92732bf20eec5b98b5d15b20e2429a923f06850cae1f28b92815b0c1ca988405015a0f041839531077e0cac38e975715ce228c34743c1860e54c41df832b11720f042c3c64516bd0f06573887712fa25ccbab8a1116d10cae1fc881327865bbcb5f8e5726c61d8c5b080b91eba0caca93839115bd0efe1df8c1b10ee) (q (ReplayFast.packedGroup 6 0x15541fc877d26c620444008ce32a560bcc3e9870125cd1d9e08b8421229a5a7435ac2ef1ed63da4382810a8d47045c21081c1054e0fd4af780e32022586a33fc2a707ea298a337d12505dd093e1278b60882b197ca758d0710222004973879d0829187e1db93728b2b00e429144159cba1c2cb4e435780de20da162c0f706960d1c63f828b0512136a13bc7830a265b64a65424f861a004c34080690c7a236a0d5c2ad2371066618680130d022d8403480bd042506367188a9c8227159c9df40bd8842476c8cf912327665c0203cc5af1aa6187c32388c7031a2c82009c079119e01e40098aff015a02f412788d307460bfc1f785af0d02066440993c32b520d1436d902d0356044c3c594f30d6a21220d5c3a305fe105416241998b5e10541d18199040606ac6a9827713820b5663c88a7152d09de1d182ff082a47845b441ab840606aa0ccc2ff04ee0b544e08c7906ae066452b8a9f14424a3454d42d59e7e47844ab8a40849b0b5451a422d8d1654844a28bf116b502f60568aff002601e412788d3017903ee1168ab2817b02f410181ab01f6192412685ef165a4c745c2424d881e199c34582c11382064c79d8b2b24ce2cba0d5cab915762af454185ef035502f62d781b10cce1a0413b824d1e7e270463c822d23da0d5c07d859504a233ec05e45958c8e35c434643578cce16bc32488a70d1a251429f8e3a84ef2ae455d8a23157a14fc2f7952d24cd093e45e8078849b340496e8a2c82270e8c17f865907de4f0c409952527aa1d8c3b895a9279e0d140bc902d0226569c8368015056600bc2c64113849a093c00d8c6109ca19fc80d40bd9cae039c8cf817f1cae0fbc9e188132a4a10ec3b885190a3e0d2411b8cf30b521864440889880f302f44658078817b165403c801315fe02b433786a3017a09dc5c2931d165a1a04a68811314ae27a454e427795fe004c03c8595015a19bc35185ef017a1a043fa81130c92191c1288a57152502f62d78d53017a2dc45c2864518f24c7483d951b28ee2704a718b2d07ce0f9451f8389153a09dc3b383570cc6214406f93c8817b16bc6a986810fea19243238645152e2d545b980bd103a4d9451b47f5880a199ca3b83070d160b0452089cd032623dc59788772bf22bcc56c87679fd2203a351c8b900f119be2028681157622e455e83070c92191c3228a83155e228c559459595fe02b4555840f00f2004c200c8cb080110be58e931d168110063408b3f08022cdc45c811316822ccc213c647060d1006322830711722d021eac3f72dc50c2e3a1829a80f301e40098aff015a1a04185820e879b2aac6808b1c86172d94340900f079a2cd41ea830b08022dcc5fe8b54880319142f48beb16d10c2e20781bf0b5e22dc6a9830b16e22d5432391730a660b0451b952703260e6c5918fe9159d0c2e2d78d53081e0fd43228c79058227340c7819311ee0eec1c48b2305fe107c8e3830a87ab03ac21743cd8d02403c5558ab9156606fc3228c790bd227345f588f7157a0eec45b8abb07360e44550866f155103ee54f8a9b01f62a3203ccaff00f21d9c59a425196424c745ae423f8c8a17a40b7422d964a4c745b94079815a1a0403c820e82eb2dbc5f88b5482df199c34582c1139a064c47b8b1d2b9e2b7a03cc0ad002622dc57f817500f222dc52b85870b5e354c20786670d16273447b8c3880f302b400985af0f7e04a40e38aff036209441168d01032624cc79f8965138231e41e688131cae05fc8f68e27028a37d40668d2102de0124010891700f223f44fd807d0d460e4c11f43cd8d02354c30b8e1e845b2cac58e8b2115be08b459642518b5e06c434088a31aa6185c70f8193163a2c942008ade82eb22dc0ba93c31cae1d8c05c8aab1eba2a8a0bac5af0cce354c5558aa3156610142ca401380262d82080d2d91975004e00981750202234c128429f8bf22d12128caff117a01a4101829f04a2233cb6b975684a3080c14f806901c6545c101840f0cd6233c7b096d70f12497c128954f10224d1c441953f10da0f5434582c1066e27040c78f3b25623124283429f853e179c03488cf084e5d5c54a8a170ace204c32489132292058c0e583ed15cd0a7e034866b119e22b43d193c30ec60a7c3248ba117662ebc29c8cde853f22b49e1866b0d16270479d83cd0cd61a2c4e189551382103c0de87f5175e323c60c8c4d112e0a7c1f684150746262a3facbeb17663074628829f07da1fd2456c66b11061a2c3b7c9c11e76190e3258b68884f01a446797570f46192ca7c410180262bfc05688d30d020834b7788cf117a04043228199990229ec9468c8482035d5c2079477261e04040cc95ca82eb004c467801315fe02b40ba41898ede1a420bac8d302ea06220d5c64917d505d645e8203157201a4b6181750f464f0c321876319be2f520bad483170e19240ba4189a2225bbc55986452dde520c45e8bd102eb2fac5ea401396c201a40098b60817b0fe49b1865f0efa1554ad980e10c2e05d42938ce109ca138c4738dcb2b5e11cc39584da802702f44658b35084e02f457f80ad0d0222e40898013035622b444197570311220e3248645152d062633588830d15004e00997570cd606243228a7b22c60f9460b4189a8ee0622259c0ab0035109e05e8aff015a232c5e78bc70efa4f0c45c9483084e2af425987c38c92) (ReplayFast.packedGroup 6 0x20ac30e8347082a1f6489b4415833216bc18680130d02093c46d837708fa108418b83f9038220ac30e834706263decb3886171aa610540fb94dd29461d8c0e7806d21aa4b2c14c86258f1a1c443128c7914f518964e388f3147a1c743db461d90222004973879d272910561fc821301ee44d420a43778d02093c46d867d07f20704186801306ee18741db9161055e0b9c3b287831c6d187608d8119022e084c8cf96651b9643ac98f460f8cbe0bfc30e93d486ef0c340098681049e236c33e83f909d606642d781c10dca0d5c1bb8389076e0ccc8b08f5305fe067c1b581a51cba0ab4157801b0f1a1e7c3b2919f25ce331c3b186c90426185c6a980d90c1e30cc1a588b1006a532c456460f806e32bc0a684d9299614b434789cd11ee0eeca9c8c5486ef1a0446d86e50cbe0fe4210837710264f0ca9296d727aa1b240ad891486ef1a0446d86e507f2108430b8d5306ee07dc3518415104e0bfc1d543778dca19f41fc84210426467cb328625215a0c5c98f84fd1101093e12787f9061a004c1bb83ad0c1e22668f6912310260d32307c8bd033216bc6a9824f061a004c0e087f91f2e22622ccc2292796422a1bbc43b061a004c12787f903823e5c46391ed224607e408b80f9084205240f9860f06ee20549968599086924561ec83030f3a0bc2307c24f061a004c0e086810ff23e5c46391ed2246115c0c08659033216bc40989b50c1e4e142f385230a5a21da463c8bd033216bc6a9830d0026093c44cc1170b951fe60f5824f83fa093a2f9c3ef290e1634b38424f87de06642d7830d00261084340824f075a1fe437281f527fe213431a889923da204c9e19525069a43fc2f987710d6e4ccc12582ad05e6006c37d81b70532023430c8ec291330c3400984210ff206642d7824f075a4ffc372884d0d020fbc30b8d5311320f64177914d1d8522661868013084207d43168635033216bc9ff86e5109a070441583df1132092ca558d7b0f06042a44cc5af1aa60c3400993ff0d02185c42682f30f421c1476147f9849e0eb4186801307de06642d7842111320c5c3fc88bd0c4e10840e0884d10260f7c1a3904302f20c4c08581b30abe092c71a90d491330eb41f782ff27f6091c4a082f3055a4594b8547f9917a06642d78d530b95162621081c110564b9c1a3455f84961ccc14c424f8876093c1f7830d002610840a49027278654941eb44fda9764cb2127c43b033216bc1868013084205242af86e503ea18b42c4830d002610842af81f50c6e18b437284fd033216bc6a986810c2e213438e8f1d1c56093c2dc81351e15157e1868013029213f41f7855f05fe07e40cf93d30ff24f3c44d8525207232bc7d1455f861a004c0cc85af02920fbc21081f9104d13f621d852d033216bc186801308421a040a484fd0dca07d42af862d0c6e093c2c4c2ff1dba57749ea82552279093e0fc830d002605241f784211132093c04b933f26920f649b9424f83f21a041868013029206642d78d530d1e270c489861707de1084127858907b20bd49c191f929f622022c4c1f902920fbc21081c110560f7c9ea83ab26e652ac15687eb02c60d0438080ed0b1209149658a50849f0c3400982ef05e60f6415691f926e603b47438163259654cc1274899801e11449c183d907561fe47c444fd83320c3400981490b5e354c340861707de10840fc882705fe1f6c94993d309fa1fe4440ce8725962892413d67127a60c5e1ec89e6833306644698316901f3a1ca4c8c328b8710ec73782451f2232bc26b4317833207f47f7831716c108c62b381c10cb25634271823086ef0bb49029030862f070433d830d00260664602831706ee046408d85c32eae1c744078eb08b8736c42e1480f8bce0c3400981991f3a22f42e5c71d10ed170608d81190842070414d882705310dde0e0867b061a004c2108f9d117a1a041bb85c10b962d3c53588768b97159c7fe88132786142caa045c1a6ae197c33d81c1216e186c27285c303025c021bbc43b061a004c7ce88bd07de1e8cb50842126ae069c32f81c10b9642dc2e685c109ca138cb80845106ee024c26b873d0e6635ec35b4377a70622641ec84fd09ad0c5e340855f062e06641bb830d002610849ab81a71f3a22f41f784eb09021e8cbab880f0982133c44c8265110222b66a08e971c8a00946c04899a3f23fdc179480f980a06641f781f9117a0c340098f9d062e1e8cbab843b06ee10849ab81a7101e099444092c30526130c25b8093049603dc48a891b1d7a3a5c7528cd91c89220632f8421038208a4b8082ad23720f7c28c832d865a53aa407c7a30cbe4e0c1ec82af27aa13f49e992e708a242021bbc30d002606642968f9d117a220218bc6810abe1e8c0cc88bd180a22641f781f9061a004cbab8f9d087619ec186801302361a042af811922120c5c07c8377086a3a1c27e84b7194e0c0c2f0934f1a6d0dde33d830d0026046c340855f062e046407c842103820ddc25b880f0536209e1718229290d0dde33d85dd0bc215b42b7934f06ee448a18bc8271fba0c5c2ee4899917a0c340098f9d0a5a22062f388778d1e21b66e689c0901f0a647378435950a2b545128435157d093e54281cb07da2afa0cccfef061a004c0cc824f022e1fd21b1c1170cfa4014adc879b116a1b941ec83cf05e627b4385806d2c1e0d2c1b183468feb))) (q (ReplayFast.packedGroup 6 0xc5c7bd882b075613a41ab423997f208e22b1c3f70022003c0bd93831b960f649bb414989fe06642d78d530d02185c09985150cce0c34009842103822ea4109868b022e270c48983f902920a9c3bd95ef05de40443cb903682930fe408b83b708420fb40a481f50c5a158c2ad858925d60f6415785bb0c3e0eaca5593d70e56450a2ddc3f907b20abc1d594ab0f321f4a2c4c14d1d0e03d43e287ee8ab71f442ad456387f2003c9c183d9055e0eac9e8879905e61c043e9855b82963a1a2a6c063012d145628a85bb2d7e162228ac30d0026158c08d8119022e06642d78d530d02185c0998421038207ac2c483f70cc2467ca3990eb105652242ad82e30b763f3476e838726fe145445c877d26c6475c3e945158a5a15343e885150d1e04d4a6589c511e20fdc9b18713066e30cc5fa45bb861a004c2b18421023604642c4919f03f25224171813303820fdc875882b0ab6463c3308117033216bca7f861f0b7622e43be93632956213419b872d0e1e1f4c14a84b7026916ee8cf94a311364b9c39687d30a9a353a2c4c30d0026158c08b84fc8ac704cc18680130ac61fd427e4563861a004c09993b3233e0fdca7f842103f24d8c408880119c60bd417983d90216380473b8257076e463c9b9455b8f321f04ad744ff91a604ca27ec1330d0210de4698212882b467ca4443ed950a2b2c65d8abe83970fb432481ca86ef296c123901905e50da61d293fe849f1ccc39e86b6834b091c4a081a5074a067c1568599003508ce8a686b505e505261db8826826708cc0998681033216bc1868013029207e446d934103ee0da408c811b1f9a20dc8c78dcb0aba424c078803f049e204c9e196bb0b5253cc2b48619109e135c89c8e5c849f29c4127436983ee4d041fb842103821b94162882b07be187415694dd1f9a1e2c97e96ff045638546e5831300da0a520a4c23302661a040cc85af061a004c0a488db2b8e0fe421081c10dca0b14673882b07be187417383a506ee0da41a581b3262a4f5c03690d5052a44e49e14377874a1874115827d0f160bcca758daf0f3e1e743178d7a85cf0fe47df9652829308cc09981990b5e07041868013075a05240fe82e703d63e5c45e86810aba29c4426889901e61a0430b8d531daa369478e8e2b208a0d5459042e782660c34009823303fa29c40cc85af117a07f421083ad02920fbc340855d049e4f0cab494f30f161e8431383d924a508ce099830d002608cc08b86810aba2fa408d8119033216bc0e083f905ce22f4a46918f1b960ddc1db8f5305fe20f486080f086ef093c40990ed298d0b9e34088db03f21a0446d8133061a004c11981990876045c340855d17d2046c07c81c1029210d40f58f9705ce204c9e187e129e640c46a642e78b5e093e340855a8467093c37281990b5e0c34009842103820b1417383f910560f7c1568377076e0ccc0d293891cba1e7c9738233231e43046e54233861a004c0e08421033216bc12782c50d020b9c1fc882b0dca0ddc1998e5d0f3e4b9c1db83df055a084c11993c3086e1ef2119c24f061a004c37282e706ee0ccc72e879f0f1a10840cc85af058a070434083f907be0ab41db938906d6067c099882b09d22fa4673867d0c2e354c34789c3138e244c47984bf046622743c595630c8108ce0e0842107f220ac9738ce7295618bc6bd907504660d2c45880350dc652a43888acb157e1da43db437782660c34009824f0dca070421081990b5e0b1434083f910560f7c15684e917d2339c33e83ab09fa409c30b8d530d1e270c4898357104e12fc79092bc86af198c2ce94dc85cf22f412742c587b20bfc7fa424f8d02236c21d868111b604cc18680130842052412793c3204e55a4a79878b07b20bfc402424f826607f40cc85af0d02185c6a98a710aba3ac2099c681049e0c3400982c5022e04cc0f591ed2746084a099c30d00261a0412788db033216bc162811b106e046408b80f9082a0ddc23e867d0cbe0fe421081c10c2e354c0f58213233e51cc8c7957b21d6521c05c816105ce0b8c2b88e5d109e4a1409994eb069614642b141338b5e354c340861711360cdc95e829500ea04ca162c30d00261a0412788db06ee11f432f83f9033216bc21081c10dca0c5c415861d29d61e0c16287bd09fd0b16340824f0cbe0c3400988db06ee070421083f9033216bc23e86e5062e20ac30e94eb0ec60d5c20a86171aa60b140fb8589039e377c1899207259601b486a86250529162632f94eb07f238541a585190516158e14484db14d63ac2162c1990b5e354c3408617049e197c186801311b60ddc0e0842107f211f4372831710561874a7587832ce20d5c0c784150712199c10980f706960a2c13e82892d3a36bc3cf879d1af6158c16a89c1139a16244d588f70b761d9429682c508be532c6228c55174a57d463847659aa61a0430b8d411d7a3ac41dd84950a9e31522c4c65f061a004c0e0842107f206642d7847d0dca0c5c415861d29d61a04109969d0f1a59c430b83570b1214b429c82c5168916266a987632a71105618680130d02093c46d83770cfa0fe40cc85af0842070420a86e501f2045c08c811b0426463c8cf9473294643aca4380b91026226c2c482e70c2e354c94285c100ea4af4099ca3d0e3a04ca20ac1eb033216bc18680130d02093c46d837708fa0fe421081c1062e) (q (ReplayFast.packedGroup 6 0x13f417a82ef229a1c4c446873908c21352389c6810aba135c23088b71ed113f615382ad09fa449407892111af2135c512914d1cdd1c3e40587fd2a061c3c177914d11111c3e15382ad055e08dc078872f1af22fcc51246e3817a29c4034830d002610840e08681001e157435a8563270a0bd49c18d790f1a3d4c5198a3d147228dc51387690bd254e235ac809026519be2478f128cbb232c09940bd8266232c05e462f94d23ac2313c62f24f918962a78caf09ae18760a29498834f045c2109357034e0684b8080d90355023e0478f3c8baf0bcc17786fb021513f61ec83cf09f9158e1ec83cf279d13f6a5d90f289ef293cb2e8a5284bb329c94a40bd82660c340098681017a07f412e88b7074e0bfc35183f90cbe1c543bc83aa859f4f3c9e9425d84ba22dc09942a3ac221a2c3248ba284bb1a0405e81fd0cbe1c543c1830d002604cc40483f90d4607dc08b842107ae0b3c3b3825d071222441d8888f05460b540fa863709ee175c28a856309fa2d222ebccaf25021656021834a89ef052c0a284f725050b56b3880f7046e0d2a151c30d00261a8c0fe81f70d02153c88b814529320d2c0b182a3167616ec2f483bf0b2a2a5a151cb690bae0b544e089c31e76244c1fa94e91e660a8a2ebca990a062ce22ddcb7b15321656324892484bb0c3400980bd0d0207f432f82cf0ece108438a8783022e0f5c3b8813310120fe435181f70756505c1a293cf030a097430a92810ab62254054969d04fe2d142b1d4cb0bda5c9a2adc8790e6250c435b425d8a9e1d0c04a825d0f750b3e186801308421a0405e81fd03820fe432f87150f06045c1eb83df055a1dc409981f726724d5c417970102160684b1f80dd1122223c16790bd223a13dc0a6851318ba2d1228ad4cb15222cc42818b5089ef03740a58594859f239c2379116817b04cc18680130d0202f41678809250d109656f8b8f15e50fd62128b40817b04cc45b80bc86c713f475840bd82660c3400984210d0202f42d783630c2a0fb40fc8661233e2024a9d87910f060f4c9d983d709fa13dc1d894a3282e43540e7878d09fe0fd496544ff947a290451b8a2d1462191429c95d289ef0c3400983d707ee027c197823707120d2c0e784f689fb17a42f68b4689ef4b2c5178a41144e28dc51683e524810fd61fa80a9112910de1678132845308a494a43f5aae60a343374363817a04cc18680130d020fb40fc8661233e2024a9d87910f060d8c1e9c1190236528ca8a83b1046d0d8e34081f902661984a9d87830f2220248cf85af061a004c21093b306c622441d8888f10f608dca8a83d325fe019476185e916bd0fb60998681059d0f4e2108233222d0d8e40483f729460cbc124808d28050cbe11b83ab224a0f4a05ec133061a004c3408b61017a0b3e4678212834b10840e082a70ef60fd464495ee819303245a94199a09a0b3c5c24149834a0da2099c14905fe04cc28a81990b5e0c34009842103820cbcb0281f707ee5afc4158633055a0d8c08d81f303d60b8c27483871b965284a7092a486c70fdc0e0842105fe20acb0286631c0213da197c14905fe0c3400984fd022e0cbc0d283a517310cbe1868013029213f43408133033216bc1fc81c10c660ab408b93f70a2a199c197843706d64e2417987c12786185c6a98ba90d160d8c4e1891307d910de0e0842105fe0fe4415811703ea18d4316843706da13de17987991ea110de1c382551af6382a1b1c2f30f921f14619803724390cbe1868013029213f43408133033216bc1fc81c10c660ab408b93f705fe1454333949d0756409c30b8d5317521a2c4e1891307da156c0a693bb0bae13dc5a941498a2a04cc0cc85af061a004c21081c102920cbc1b196050cba395c0fb92fd086e04640f9905d212608a427f88b527523fec274901b250a5d0227fc84d278652443e597410ed910de73b86e5086d0d8e1978149026606642d7830d00261a0427f8213022e0d8c73b8437909a4f0ca48876c865f052428a8133061a004c210832f2c0a07e472b81f7076e4f1c61f93831026531a197c133061a004c340832f022e10da197c149026606642d7830d0026108434084ff076e084c1b1884d2786196ca6894910eee1f3c3e585bb26650ca62ac8b5a83df28349c14149826614540cc85af061a004c34086171aa605240f781f70ac607ac30f88b9023604641fb96050b5e10840e0884d1b964174019803d065e170414a82e3049640443b68328865f16bc3e88bf7065d158e2d784211cee158c33e879b116a1b9486a82f325d2583cb3894a304fa54522b1ce770b5e354c34086170842213433196dd0ac6187430f8f1d1c5616e478581350e823d5230fd751146918763e787c92956162615782f48ac7198c73b83f72c0a10840e083171ef64bf44158dcb29561f0486a41ef89fe06642d78d530d0214543338ba9042607bc345432f9e3a38ac2dc8f0a84732a4c5ad8b212bea2cca0f7c1990b5e0c34009813306c621b20a4c4ff033216bc6a986810c2e04cc28a830d00260524b0281f703de046408d88b907ee0edc11c86631b964dfc82e803d1d0e4fa4a5441ef83ee0fdc099830d002658141db81990b5e1084331856303de0d5c9e381dd09be1624181832f18e9162621081c110560eaca5544df8f32137a1abd38307b20ab498f947283df0fdc21081c103de) (ReplayFast.packedGroup 6 0x2f411480690236045c0d295ef03823d4c153815a8237554c0e082a7101a1084340822b0232046c12d833104262f84a8a425b823604641098be1294508aeaa981c1054e108434082ef05ea1c1c11583b11dc6486412d86e51f7508aeaa9868121da084a114c30d002604cc0899553017a1a0467d86a3042501ce044824900e5044e32e8112829319243238a92822704cc45b8113061a004c0998149017a045c40684212786196cab494f30f163eec36d924b2d3a44941d8889124324edc97b41efa7c2270a0c0d4cb21865324ac5958882f711342a784d2822704cc0c083b1074e0e241868013017a052408981f703fa045c406842103820fe49e188b72a4a1dc4448822910f6223c11983d7136a07bca4883df18fe1adca47825702c606140bd80730296022c115825d04fe14e42f68c3317f509fe5648c330d0a2da45488925166109766318539190d08aeb498ac915a217b4758417b87124c5488b817b0a3e1464a889275159105ee88b814d0a5a144c0bd41858cd221d20bdc515030a17b45488ac90c921a344e08f3b02f610920c2c5bb167106061868013026602f40a48421101a045c0c081c107f24f0c45b952504520f5c19783df055a006c04490d5064e3eea0c0c65908ae060440a8563030a16ac2b493328227182c08981a684530c042b5418588ae06049c293bc829302f409988b727862034186801307da395c0bf814929e653847dd818507620d3467982af10e10616a6b8cac829305fc9e183f9101a1084a92919f2cb60f4c1eb888481a7196c0e087b8819f24a457540bd8266232c1868013019e02f409980d303820a9c08b95ef1ea601a40ad40d3861a004c067811701a6492c05e8069026606140a4815b88420bbc38381c107f20f7c0ad82c504510616067830d0026034c925811708420bbc3838133030a4864372822983ea1e8431695692a7506161868013019e034c05e86b500d2492c08b842103820fe468283df27060c04162800f03ee06147b495ac81a70c3400982af019e045c05e81330842034c1d88809224a08ac3c583d9038254eca6e862d05ce07d2069c133116e04cc06780d3017a1ad4034830d002607dc1d38117084208a43558f692d3a098490c800f27ae07d4a47862d255254ea114c2af079e0f6408b84210f1654ec31682d503e9034e35a830d0026045c21083cf07b24db4a6e93d5059e114a067c133119602f409980cf07620c34009842101a608a415382231eb63ce49a48e590e86226cad28c312d6108a606980bd00d21a0409980cf07620c34009842104ba4d2435a822906c6230c13f81192946084a13fc42105de2504372827f06260d221b1c133019e0ec4069825d0d6a08a4186801308424d2434083630232528c21b4363819e04cc18680130842034c12e83b10d6a08a417a82ef1ed63da413f933306920fe4a6e8fd70309097606980bd0d0215745388133019e0ec4186801307b20f3c15682af0d6a44941a3822b051a1e2c1b1825d1eea230c8c7821286c7482c82d8b6484bb0c3400982af017a033c09983b100d21ad4892822b0f16034c13f83cf07b20d1c21082f30f42281c18981f50c5a54ea069c0bd0266033c1d8830d0026202412e82a704465d34ad283632d62034c01d811b2a29097605e830d002604cc067868110120ec412e8363298e046c08c83af1b96084a1d7c8cf02650d8e18680130382108409980bd00d2033c340880905ea0bbc4a0824906c61b947bd85f32ce252241094363861a004c03492f90f1a1a042ae8a710762099486283630e8623b4140861509fe0d247218e951af23ac4ac189f886c70a6c44a92112b8109761868013026602f406786810aba20241d883cf055e158c892822b04ba448c2ad85c084bb0c340098133019e0ec419382af017a2024892822b043e158c467825c864f092c398829884b75814109417b8cce1a344e688f713823cec1fa89bb2d462cba067c65d017a01a43408a7116c2033c2b0861506c5033e05e80690266033c1d783a7061a004c210868102f6157412d811b26b2329c01a8327291e1c3c448888f14910c9e0998887019d096e97f855d08424bac37281f5079e0abc119862d04264dfc03182f31ed63da43978c291122134a0bdc0bd00d204cc06783af061a004c21081c10d0205ec08c811b0aba221c12d83270662545410943278d0201a4538855d110e03e415382e311224b8490895152a0e10d212dc25b0e1e223c44884da84b7096c44892e084b70f3c1ec92110b2905ee09980cf074e0ebc05e8069061a004c21081c10d021574443817b04ba0bd4177833127064e1c38380150dca07d410987a10c5a0fdc193825b276109760348b610cce29c415382ad01e235e4a608a2f144e23bc297417b8842003cb38938303ea0f641e7862d042605eca26834a819f02f453880690d02033c2b0861506c62d82067c0bd14e201a4099830d00261a0427e811902361574437825d21d62024a51904719ce033c8228d9484bb0c3400984fd023604cc12e80bd0d020c3400984fd0aba046c034813308421ad42b186e325c21c3c44684d68e1f3f2484346e3a42252d227ec0bd02660c34009842109fa1b8c7e380972692018403182a7055e07d417987a10c5a53cca9d46e38266003c12ec80904b913f605e8a7100d204cc186801308421a04371855d0e1e)))) (q (q (ReplayFast.packedGroup 6 0x236cbac9401011d03de05e800b1aa604cc186801301ee18f45a78095061a004c2a78d53017a520c2f3868111b65d641f78417040610ec32f822b0abe046c0ce952b1032494442587e32b5e3334181876301f20d1401782f30502096a07bcb4f1aa6179c34084190c7a153c46d83ef082e080c21d822b034a242407b85c31f224b3c38585e081ef39bc69b8091046d002e186801301ee041423e810502660c3400980f708461a040058617017a0fe445e822b0c1e083c27381bf233e0384ad98633046e0ce415692f52a2a045412983871b8e01bc21194a905e60534459854f04ee2b22082c133061a004c07b800b017a1a040d8810508460fe445e822b041e06fc8cf80e11c221e7480882ad2416372c3dd813500e50416099830d002603dc340800b017a108c30b865f117a08ac10783b7233e0384082933d0302044408a82e3291106067c880e1233e06c41ab80631d0e05342a78b8d03022b22082c1bf07f2108c48a93d507be2004156879d1b96045417940f78d02197c46d843b0266080c1868013082e002c05e81050452091c52d901506ee300c07b8fdf283e56a2114c2ff07de4f5440081ed10920954ad38c0327a507b617f83ef1f89041605e800b0d02236c099820317b6220c082419d8456197c08d855f2a561adc97383031af606741a3410590da1a2a005c30d002618f4340822b11b610ec099830d0026002c0f6808f1952210c123813f0e8a0a62047c2ff0456197c21d841707de4f5408288010286023c423907502164fe4acb41ed85fe08ac32f843b082e0fbc2a781050236210c12390150fde54ac6f8410585fe08ac32f8203082e0fbc1d593d51002023c42390750d6e070c31f86910a4e40e49bb408f85fe105c1f795e92bba095412981a320ea0364003400b820a1a04115865f11b610ec099830d0026105c00581ed011e53bc3a28e390e021bfc17882f3223a17842cc814300ce117c291408f861a004c34088db082e04cc101843b020a002c0f6822b0cbe0fbc05e808f08be08a409f8089028a052c0d585250a4643ac44d8345068e397cb0182f31ee64b1a114c68104560c3400988db0876023c22f865f0406105c1f780bd18960a6496181810492092c98082290fde54ac875801b25ce1adc1a3856f0fd2580c2ee88190cca0a8c4e08f3b17922e6c5a841ed826602f418680130e9a07b4743813f028a052ca4c92eb101e3eac84541ed97762b3cb0889c117720d9456c400b820a1a04115865f11b610ec0998203061a004c20b83ef017a153c0f680950abe046ca9594ab25ce1adc3b19709060615b40178819068a096c14093ab0015096e26e84db0ba60f0a08dc0950abe153c7b58fbb0f42042c27186910a4e114409e80d102364c04a4342299ed63eec196907483db0414340822b11b610ec0998203061a004c20b83ef017a06940f682290bc2447c74386251f6234da114c54f08de3e443a38e6f028a203a082c1330d02186c2a7822b0cbe236c21d8203061a004c20b83ef017a08a404a855f020a54aca5592e70d6e1d8c18187e9005e171480d883f1032163c07c800b8016096c6668b7284b71f0c5e18bd8801719140058ccd261e095e2058b2e80175b0c0054105812a157c2a78f6b1f761e8408584e30d2243bc4dc8451027a034414d811b020a521a114c6810c3608ac32f88db08760fbc099830d002608a417f87db0756095ca9594ab04aa211caf4425785fe080c1f7825708a24f4c9b995a72bba250c172837284af153c12b95810a4908ae35586ad08ed08a61868013017a1a0446d83ef082e04cc101843b034a186c2a7865f03da08a411593d504ba407c26285c28457105c3f783d906020bc4473933d0b8508a62a7843b082e47e4115901f0b8507b61868013017a1a0446d83ef082e04cc101843b034a197c5dd8acf2c2227044e189a71772096c11483d927aa1fac12e843d08a207b42c5425daa56153c44d880125ce529c3c9852508de18ec09e938b0bc9096e05e8acf0f1a2eecb0889c11e762ee49558ad8845747e47b5854f045608dc12b84d7027e022c0a293832e86149212bc46f036e093e34887a08457153c06e80910a4a584c26b41a5a11a4f4c1ec835f270d04ce0998681017a083418680130422105c1f7843b1cae03548cf817f2786204ca9296ef20c21dc428f83490b52528c18183d7046e1864127976a826704cc34080bd117a08420adce831a7a09e47534133817a1a04108868102b604cc05e830d002608345f2919f034a0ddc7ea8256834b0c34009815b0d022f942c682ad05fe105c1f7882b017a08348cf865f074604cc9b981a5045640b44a982f282b704cc05e8b6117b6354c07d800b9b9a002a099d757061a004c05e815b026606fc8cf8fd504ae172a115c30d002606fc8cf80bd1faa095cbab822a84af105c1f783a329162834319422ba33e4d641868013082e02f41158de120621aac3808237048a13dc34789c104522ee2115d19f26b2197c1868013082e0fbc21d822b05e20f641d593d526e64c7c1a08acd1a46346c623874c845747e47378acc845350a456c415b861a004c20b83ef017a1a0432f815b05fe0e8c1068be5233e4ecc41594b906d2569c0d2c3ab26e652ac12b918e82b75d5c2e54133817a444208dc249011a175c14c4113a4a60bcc12b810a817b04cc089830d0026) (q (ReplayFast.packedGroup 6 0x41ea08dc413060d041e79d8b9b112e014c0de83590322208c15081071216138447089d10c56110410e85770d99044e5cd93c5275a20646eb4105a78a239484c41038cd65b0a07dc33f05b103c65238a72817b191463c85650b0902ee0f28eb28017002c1868013017a1a0405d970f13a6083a05dc0f100160c340098103017a02ec35091fa8177002c186801302060a9c92f80f1017a1a0405d88b71012041406f900f2bbe5b74a6e8f5b1c2a49543b18335022603ec2f48c7913823cfc1e681331a022c8a089c06917b62ad45ab8b39164e2dec5b58ad1037a225c1c784ee820b01a40a48113026a05fc082811b02a7064c98e892f0a662e0a09ac11302922abc55c8abd15562aa4299840907c1044e0348bdb156a2d5c59c8b2716ee2dec54c8e7917e102ee005830d0026040c153925f00d203c47938be910de02ec06f83fb2276385205dc13501e2002c1868013054e02f40a4868d1382270c4e68f3f122623dc1e68239022634045968a8d2bf202ec9af8ac4826b01a4078800b061a004c08182a7017a2ad45ab8b7916722c9c5bb839117e2273447b8a092bf22a64ad88ad082672af4b4d8aa882372a344528b2a82272aec0a98aa8820702f4340821101e3002c18696a50025002e00588b90016232c0788069023651bc099800b017a0c3400988d3022604d452b819d0bde2aec5ad8b8502062a720cec069156a2d5c54c810316f504d600580f10266234c03480bd061a004c340884d036252448f6819d041d046e09a813314ae046a09ac0f100d202f4099800b061a004c3408135109a06c4a4891ed033b395c46993c304221db4066813d09bd04ce00588b90266232c005413381e201a405e8bdb0016495418680131aa604cc089868b1382273479f88f7033a2af45bd8af3080e4b141608d0107ca03e40c78b2f26060da46cd419d801603c41868013017a01a46a981330226046c5ed9255081206740d28e0124ee268c987927b05810696034817f0c8e1a2c4d189c103323cecb9e8b78833b01a455d8ab517960c1a099c8d30015046e0788069017a2f6c00581490d16270c48981330236234c089840706520c1c4198b5c83032ad42f68aac82f32acc2f48ab4822702f45558b390802104c5a040f180160c3400988d3017a1a0407883d5022602f40b7c6812de903c600588d301e1050e12a8386822703dc3fa8115231d03f6209825680170c3400980bd0016233c0a1806901fa22dc0b7817916ee2cac0898ab882f301a45ed818102f105be40494dd037e0fe420d82ff074e0d1441586db02dd0606034810502fe2fc44e089cd1e7623dcae7842515d505fe034825116ad05e65578aab15462af432385332d4505be50383a705fe20241fc821f21e5050e005880907f202f418680130d0222dc467865f04564bd43b886a501fa228c0a1816f02f204142038b7b047e2dca0bcc17915d64c7456f4179820a101c33595cf12ea3cec0bac2a5115105be34080bd1146002c99c86b7166a2d945b48ae7164619acae783e512ea25fc5af84032c222d142f3846f12a1050e05e8ab082274c745c14105885e2ce207ec00b119e03c605e91fa80f3199c034822c801702f400580f100f21a041078a5701fa0c3400988db042204140898389074a199c0a18ae115de2b9457885332a4d050e0348d5302860eec1f2897d20f625cc322817482872ccc5638b3d167e2fc429987691bf6271a089c3f9037e18cc15682ff1e424e746e5813d280a4c7a082c0bd001603c403c8a5701fa199c186801305fe106c1fc81bf00d21a0430b8d53155e2aac55c8abb15462fc4299876907ca270c75f952712aa226c36140fd80d2354c55a8b3916d619ac20389a880f302f40058069036203c418680130d0208441078079269603f203cc0691aa601e207ed3c31cae05fc40991ed027a0334ab4878b0db60d24a4780fd076d01e6082814300f2044a0a1caaf15562aa455c8abb0a6654a2089c16f080e102c58e410580d22ad459c8b6b0cd62f144d440f1861a004c0058069017a04141d188bd17b603c410181491e1e01a45ed89c11386244c25f811b27da2d7454f8f8315e503c608283a305fe002c03480bd061a004c3408fef14e208345f28a570b1a354c30b82ad0d1e27044d581131732296c909818f103203c44a68e15146e371c7a392ca8227198c1d182ff082e07b498f93d51b96204440091652916044a09ac14900d22f6c09a868a820b002c03480bd117a2f6c0828203029204d4345894517e22d5c1288aae826b27044e18f3f1e76244c08d8133033209446808b9b173d04ce0348b5705f62a6208dcaaf150632ec5514105801601a442680bd03623fbc0cc81050bde2aec9598b2c820b002c53888768113153c6b7400b8d020c340098133001602f4add820f01120bfc21d8417204e091c52d82f9202903de156811109ca034405b408f8a9e3f4a044c681017a04cc00595bb041e0c3400983ef082e10ec04481b1117a47b49e18813011e1d8c81393cf068e0d14017833b055a006c08a823300e5022618680130d0202f4099800b2b76083c1f78417087618f49e188130ec61dc4017808f204e4f3c1a383df02f20ab400d81150112092436b408fa7861d8c017952507b20f5c0888115028604f43ca400b8266002c07b8d53061a004c31e8d53017a520c340830d0026) (ReplayFast.packedGroup 6 0xa0a9c16b16bd05263c187712c3d046e3c48e60822f01cc05ec1f7017a043e45b8369117a2cd42d7800d0d022a5432488a71386273448988f712da547c9f394510172058c08d80cf022e1b9407b8b71165a1b240879389033e115c1ab82290a9e186208dc64907c62d9c1b18afe819f0e5c1dd40c981c61e241fe8f64817b07dc0fe80c9061a003432f80cf16822a7c08d85e70bda0efc05e8b50823701e433388a7139a23dca288b2f077a57fc584877915b1033e006865f061a16bc06785e70bda17a408d94b1166202f640380bc823710240068a95168a2d7c40381019392184a067cb3508120f8c44b8079019e2a540dd8649114e140c93b89c312e61e34489924b2a3e0a7418783c8819f199c06788a713821a9c57f40cf95365c8c54440c980f23c9a063d4e3114d02f6660844d0c26037491a85a280f3234c03c800b017a22e458d40bd80f2031c00680e100161df49c894dd1c2a10f43f585a1017a2c4a063c07900162c342048a8b0c920c1c0e440799172232c59a8b6928262d9a01ec32915c1003606488bd0192233c064803d02020034335806900f20d145bd8b7716f2191c2098bf10a6627044e389b313423cfc79d88f315d6207c9d68bd7164e091c56840798202003403c80fd02fe191c0a980ce80f32da40648149007a0034064810100f227047e080c6807b0324080803d119e046a01ec0690079046e0e680c9001a046c0a4c20302910736080800d0c8e07343b78078818f080c06341cd8c8e2c2458382d51609040646980c8818f052408d8101170a2a7457880c70ab1046e5ae811b16b504062f7952113823ceca918a9f02022bca067cb2f060e2cb2064cb3504a20034203800b0cd601a40648b0f162a191c0678b170a662fc481182c713822b7407c8f3f27ee340458540c9819201a445c8277039a2d5a13bc0c911720cd4323800d0192002c12883e3080e19ac163868d01f227044e68f3f11ee3cc4981818f07120e5413b88b7225909de17b93ff2cb109460348b6100162c445a983e3019e003420380c90cd6191c14088b70c8e2e041d58b06819f22e4064c00d001603245ae8b411636191c1f180cf20422e0a067c00d00d22dec0058b1b07c62d7432384070502286a064cb3516a6033c00580c91622191c006806907c609448108b7684a300341f1833504a103260348b61001a104c0644251a63a191c335868d138208fc13f838927da2c8a067cb69001a002c33580cf0722094457e8b0f2e662d62128caff17fa2d92067c06916c22d4c00682770193191c1838f1e818f0944080400d956207f455881f7001900f61c78b7a801b1a041078149001601a40e0803d06ca108408b800d161a2a2c58b8b0f0a6624a456e95ef0f1a031ca6c86e51635003608b842100d20034599835f167a2a3c3338bf11f06270457093f7065a3cec18b86e507e9003603483a7001a2a645bb80cf068900361d3800d0192073619a9537116e2d6a064c3af0cce0f8c0a483b117e2270c48980c903990ec60a484bf1226270c45b8078801b0e9c1d7811716a6199c03483b117e22e0c0068aee876327044e189cd1e76244c47b8cbb15e60ca421284091f7210b455f43af82922a4c5438a9b0a6654dcb518a9d116e2a7a1d3c1170842070403483a7018e1b921d3d5ef0842045c15382ef0e0e1e340e0814900d21a041fe93f7018e236c0fa83351f7618b4a6c85bd11421fac4934365807a0d941d38b34875714cc4d643a7829201a4437833515fe0e8e1f189ac87232ccc57c8bfd16790e3e0348b0316ee2ff41a2403d871e00f4039c00b162100f645c803d00e62cd2194caeb15e6504c5784073952a3fbc0398b5d28263c7a039cfef16d22b9ca0981a508122d9c59196870e7e2b3201ec00b00d2108408b82a705de45340e095b727ee0cb40638c0d007a0ca423c8073275e0c24780438f86ca22e44658069071e052454a8fef07d62cd41b18b66871f2c0c57c8b0928262c1a1bbc5ef1539031e15393f7018d0da62f78b6686cb004c0568aa686c7101414042df8cd6101c16f4135904a04d205ec5e901790d7e0348b3886af1964360435388364ada077c1bf01dd0d361ec835286371ac418d4073822a01ca1a3ca7100010d160348b568683179c4ad433f8c3e000219acbe900010cc65a78b7e84ef101c13b40db81b619fa197c1c321ad0cb60e08c6480270c34009432987b234a2193c2650d310c6e35995008607070cbad42fb869e2752016c02d06350b5629982d485f351eca8f42e78e363dda16cd525089a153c561874709b90b5633585ef0d0d07be33581ef0d150406335864702010b3e10b8e44858b3e4493a427f8cd209fa0e5c4070cd6072a140c66705010a96333864717e254845ee42a3872a0f1a140c5ef2cc509fe20495c284ef104c2078c2484bb4aac3c691e8843b14d410e4239942e24c44e182390d15096e33583e72e46101c324954b086205a40b2897512ee0414a8441cb872e4dea062c9c11e7e4f144e189130c92072ca8580c502a2041679f810484af13942914251924608fe79f8f3b04735b549e24233817225b2116cb95086508a68ec8fa4843f3f4c292889b2a910876394868c83db1c2484341e5a2ea56f20ded3e71226270c2fa8623125906965c78f3528a10676a7990ce8327454c0c584d8826b28645c7413387ca))) (q (ReplayFast.packedGroup 6 0x2c01e81290572010411894010752091c148829317c601d46da96ff0bae03e402f8fcb026e13b404c9483099e3f4a0bec03d0a7e002c00982b9008208c40c8817d0a7e072c10b8e4303d22aec1358f7922d20b3a0bec231007a04a400994010752091c1488abb1b6a49747bf817c83d314fcb308b6682fb16bc334801328023c941d4824705220a4c135806102fa134404c41cb95ae5984550419195465984578417d9e4a0ea412382911d62300c5ef84cf0525030e118800b007a04a4034834716c2030c58681f9154e59844678b188187030c099c1f91669030e061810f919e03be931803c818700f4094806916c20d1c11880ef01862e0459e966103f22ae2077c03d025201a45b083470462022434088db03f203bc98e9661165903be5578abb04d652b455440c3818607e40448f26818700f4094806916c20d1c11880ef0186043c5578abb1546270c323830707d225541e240c38026104cb3081cb16b62bc4a0086470ed2030c56b823912aa3c1a077c013083601a45b08231054e04cc5558aaf157603bc323940d045d04ce00984132cc2072c36c8b5a820f1d54348403d946a07dc558803d11962d9451a800d002603dc0708e15020e3ea4024817d046207a420481630cd2002c09983e526f225d44bb8f3f1e7625849e292911156063c40c86ef0f1a1e3c5008b1116460e2c17e83590322208c18e82a1043104ce51a800d0026032457341078b0e00f44658b65046207a42048a35001a038470a81630026032401e866909d6002c16d8ae707ca4de409994e512ea25dc47b8f3f1e7625544b093c521324a4445580f90dde1e3c3d887b304a22d7c0838b2284a319a420488ab0f623ee456682a3162107a613f8a3483cb104c00685e70bda08fc660860115c506161f18adc807b01cc0448681146a0034101803d04ee236a01ec30d00260034064804101c2080c0448681030a0af43be803d1aa6185ca4041858112080c793416f8efe214415394351bf9004e0098afe81cb19a4204964a815b1a2c347864901c9004e1188185015a004c54a86492bc6234c5b24013815a004c0fe8a34815b061411884110cd2004c056830d02de2cd454a82810c923e3c52c899d29e2552c5a98ae70bce14ec0b181530f02368c5a2416f802602b41188185166a05bc0f28a35017a2a5432481e9142219a41f1972316ca08764658b6116ce4b3414f41e5966a079432482310cd2004c05681e914220f8cb91821d142e287c48988f727ce508c5b888cb16dd087632588cb2ead07960c28a9482df1044006806903ca05bc51c41e987c610443104185802607e41188185025210443348013015a0c340f48b35050209444ba897d1e7625cc4548819043a2d7c00980ad0382022434088cb16ce141ca098b610cf63ff4966929703521394090806b25dd0876aac8f1e83d308c40c281290cd2004c0568b35067e2d4c32383a283972ccc2138b3e830b004c0fb8a3482df232c0f44139827202240068069153e2d745208185043904e604486490c8e2eb2009cab115fe05bc00981cb04620b1c09c80790c9200345b08b1111a6232c96683eb166a2d9c5a285f920f504e60b781cb04620b1c0098b5f1622234c9f383eb02722cd2163c2c705aa1924009800d16c22d943258b112aae14e450b8b4512260be216ac40f0c920c1c335801305022d9c4678b34858f004c3258b1116be243c9f341cb83962a52152c089153d072e0b7800d039609dc11882a502dd072e11881cb02dd0af62aa80e10efa4e441ff88cb1c2a4d8cb9f804325c648248c490a52d55072e152827f00e60f8c5af864503963c7a152c01304fe19ac140cb652e662c4213fc203166909de2aa80e10efa4e4470a915d2c024002135c5ef157508e6335823883d328fc2138a3282df05bc0f48ab084a30f8cae641e995fe07a496e8937143a0224321423181122da20f4ca29046229f4335840f19a6287449b824d03d108c60448a4083cb02245208a3d17fa28ca0ded4b90bbd0226005808882932b745158501161d02260448b10821f0a9492e8bcc819f191c5874089916e0222063c4e32c3d02265b38089018e052413f800d03ee22e408780cf12ee25f4489897303ca179c1188b77037a0942118c67d0382159c7fe862909c61394b0f82311cba4474aa487051fa1094654c886f2bd5079645c868f16ca06f60fb810f001a14e415e8b61168a192417c414984d6022445c80c704fe0e5c0a483430e3a54dc5b0414980d20d1ca938b60818f022445e80c703ee05241cb83bb12ee244ca3582bc82932cdc0de8a8e818f22e438e827f072e0eec047c97d12e65d5c3474089917a1a04107808904fe094455888b916ca003406380e1029214b429c8b61168a023c2728276829300340638da112fa25cc1cb866b07c6257c0c780e10d1e17e42f3800d216a2d1433c90a70a9e210441d814912b9031e3358da112fa25ccb1b8b5e811309fc1cb85ef011207940638a8283cb09fc04485ef0cce0e5c20388bf15290226128827f001a0ffcad981e515620f8c6d082df12fa03e44b9925d07fe0034ad980e100f22d9429c8b45011e13940448fa883cb199c0b181e516bd09fe45e8b3483cb19140f2963684ef4e9c304844d12b2239cba48fa884a322f43df4229aa422d9a0e6c91312d906be03081ae8393147c8dc417f827e) (q (ReplayFast.packedGroup 6 0x2f4a378abb018a08a201ec079119e01e40098417015a030c469803d0c9208c402097570cd230145b0856700d2197c32485e70026023c0e0867b0c821c7427184e50d1a270c489951f02c618e42d384571fa25c0489192f12c161c249324041811216bc2f781991c762514596853f2a8500f601e8377180a033c54383e906ee089c152818d151a2a7417e924d071a17e450b80411521030e03c88d300f20fcc05685e7046219a40618c0501ca01a432f8b612eae5494069406980d20d1c51c92d715d50396061807907e602b42f3803d031a196c0679525044e034e2b3808f038206a433d8641214e138c62d40cf80d22a62061c2310cd201e4056803d00261a042d785ef1c76251454e8f8f0fee2d6c0778af0817b02242f78b8480f302b42f38013046201e40698129001a197c59a80c3119602f4087864916c2033c403935b0ace058c2d1892500860e2c0d380ff1655033e20481532a9502f6009800d019200f42f481a5151a2c9440380bc818708c459a83e300f2022489680cf2afd01e611880ad0026043c0698129001a032459a80c300f2232c4038105017b102400685af022e02f40808180817b192411f80bd03c901e60618b35021e08c4069800d002602b401e868101fa01e43be80e50c92179c65e940f07b6368a07ec129002603f4082cb612baa2d9407fc25b156103f609485af022e251412d826a81872cd408782310812004c06980ad007a1a0406188cb01fa03945b5816b2a9503f609485af0bd2045c5b7825b02f1030e01e80130d0203946a940bd924608ca056c10f0c9208c4334868b13820fac0dd8897018602f4056801301fa03fc20682fd24ee25ac3c6829d24962ac207fc1fd155103f60878649046219a434589c31226547c0b193e7139a23dc4e08f3b017a02b407e92e5171e514459f8b3726b62ce207ec013001a032433486490d16273447b8b1d1cda2b7a061c0ad0252030c087866b00260b6c32483eb03de1a2c0b481651382270c08281cc818702f4056866b0252004c16d8089018619241f581ef0d1605a40b289c301fa244c98782c111ca25b205ec01305b602b409482310cd2043c324868b1382270c489896d2a3e05a40b28105139a23dc00680c901fe233c009810d017a575459c8e6d15d504365558e6d154503fe056801305b604a41188669021e192434589c11386244c4b6951f02d2059408280ff03fa2ac207fc01305b602b409482310cd2043c324868b1382270c489896d2a3e05a40b28105139a23dc07f80bd2baa2ce4a07850281ff03fc55540e5abaa083a056c10d0cd2047406988cf015a192434589c113863cec489896d017231cc96d8f8f05c2004c6028f87171e1e2459040ad919e04cc0568669007a2a3454e924d11a62874b708454815b233c0998669007a301446980e5015904ce01e95331485047608680d3021e28d47c7866925b62b9c009803d0d0203bc5a9410f807a2a52086c0c3021e034c467810d007a022460288a7033204e45978b85138a3d841c68fe2821f030c069810f021b19240448a4115e6234ca29810c821f00f40098681027203be3c4820d0382106c15383f11f0e0f7c07480d7060a448c08e801a81cb270479d8b8f1519034e01e948c818700f4152408f807a4442020c961274e0c849c7403d8462002c00980890082030c15c808f007a232c09980cf9b9a25d201ec0e5008208c4009803d0252030c15c808f08520ffc34080cf01de2d84069821081df002c204810f12ea3cec5c78b22811f004c01e80c305720104118800b01de232c0998975011e3cec29d813716ce0524af98b6082934b345a24137801608c4020801301860ae407788cb026625f44b986692eae267a099c40926f22bc4a118adc811f0ffc06180ef26c6023c00995250ffe338ca958fd111961df402082310cd225d44be8f3b12e64a4434788190bce04cc65e85af043904ce8ae825912b2039a047c0c301de232c0058013057208c40208409011e043a077c013007a04a406182b904620104204800b021e1c74077410fa6f2061421840ef8026030c06783ff01ca16f43b89525100e20c473186b704aa1a2401e81290462010420484290cd21a044ba897d1e7625cc455868f0f1a179cb2d81770422448c17940e5807a04a438e80410026030c15c82310016039456e96491625039602082310b0e5a3a067c089008210a479340c3808208c4005806916c2030c06780e511962c640d28b2c81cb08c4020803d00d22d8406780c307fe198c46584090016004c5ad86470a6a5a8c66d8af10f1a05ba067c4090016504c0678306818700f4094806916c20104118800b068e030c0728647161e069459040e5881219a400589a1104a2cacb258b0a818700f409483470462010400580c301de1a0cb4740c3818600f40948347008208c4009832f121a1a0c334800b0d1a273447b8b11081203942168ad481df052458b40c3808210a40774041808201ce4698b3480832d9409980410186043c0058b11002603bc20b82b904622ac45918ae712e22d9a020c07301862cd40fc88cf007a05f45b0853f026e08c400982b915ce002c02083ff032254945588b67159a3de43a6938f0c124e9c3f5890902c6063c19189632789064601e853f0016004c15c8041159a5d5c10b8e430d020b3c30d84cb1ef22d9a09bc0130836) (ReplayFast.packedGroup 6 0x1e240648f6101c6149c8c380ad0f4e01fc1308127291657940ccd2c703310b7e150822319de11641e08460858f0b1cb6b8000858f0b1c09e82d99eb20b4c3c48000858f04f400982a103fe22ec154828d11a200043c480c924be11348e69187015a1e9c1ec8c4b20fa01fc1be9265109a06665b08b6503320b1a112c2251fe623d2154c2a91ec20002154c2a905ab1a7400942a984ee0aa492f80008553004c0a681ff054e0aa4093806b0266226c169828b2d290a36466801284c714c45a242279d12089c7424261aa2e0ff444d82d3015a0d3436f9077100244c211ec28d0e99089e3d98e8c843714147fe421194ba42cc63341e391a2004a0ebcd8905a506ee69381bb04362cfa0ddc39b07262c720d0c1fb002504ce26d8132805b1f5c016417d89ae08445a2415d887e2d1209ac3f72049045e8a29440821f115c978410789d6000206dc87f0bbd01b61b5818b022e043c26d81bb01b617442ea84dd00da04d4130827d04c605740d0908d1f5a06b400c817d040a082446683b503ae0534174810683af43e407a8cf91caa143c2cd8f4482fb0dac03681a1035a3eb40ae818b022e043c26d81bb01b617442ec85d509ba04d40be8653089e43e4828843b09c6082c35b8e172862221c1da417d8316045c08784db01b606841b5806d035a3f547d6815d0baa04d4130827d04c6075c6d580190cae54f482883cb02f9075e68f81d729c20754828850f19c906861b580db021e045c0c584dd09b617542e881bb02ba0004228865321f20f0c8c392f082bb0dac0c58117021e136c0dd80db0ba2175426e806d026a098c0008451089e43e40ae81a125e2448c0d5415d86d606ec2ec85d500da09841318faf1f5a06b40ae866120a20774271843907ee1adc1da88870fd105760ae8fd51af203f20aec15d0f7506ee0e0908d224d05f6274875b0b110576171820f087252bc1ef410f822e043a09ac11701b6062c9da870d0267089c5a2411781b60dac036828324321aac08b94f70c5a19cc33d81e3211a3eb484a9619026610ec1db8a0303761182099c43b0765045e1b5806d050605740d6811706d601b40ae81ad01b6159c14192190d562adc8d5818b14925864978817d01ee118208bc231013d043e0c58b45090242a4113410785c60fe4a434089811213745a240dba29a0b540c582d909b6036c1b5823d031e0e2458f8b51026a2d8206dc18b05b2136c16a81071176045c1b58133031e0e2411e80db10420d844b2897908760eec087410783160b6426d82d51182041a16cc36b05064c540d8823126c10b560c5836b0902089c1418d5085a3025c04f806509a50b3e7a786dd214a166c271845c84df36fc13789e2846b1554000423183fe004a117c06b1b85089e1138231045e08d46b142c79d9e0b0676987b11d750af68428e46854b0bbc3b982f285473b143d88ec68543195400941779d123a0c0bb8dce853f0824009414989ea42ac8e78148853b1bcc8b542938e5a1d3a140c12913ea35e20bdc57f02f509fe3c196b684f70e94947427781c60002135c8bb04f5096e3a38ac30e99096676c82591dde1ed477442599db209643d98ee684b31ec476c4251abf210c41f38a9c849f3cfc67f8ab0847f41ac5b242338f0e08ca11cc75b0a4d08d6118848d1aed08ce22790788463089c11784a309163592117c4a7094a19ba114cdb706fd089e4908ee10952124c78641bb8376083a10ec48f02c908661a582ff076d085e32a84588423084495f93372bb1084695f82110936120c6b242119ab6123c77b41fda502116c7a792f483f3159c0d6908d1f5a0c0c2d286ad08b907de8ac86e5229601bc8cb8e5c83df154c00041e98c0e58f20f2c33b19b9057e0af83de83b321a409b41cd9f76093a0e5c54b000106f60038c6107ba0f44017876305a243920ddc3f72b65069e06c8000834b333c48f930c832321fc871418d81c61e042aa8524830b132480e418190d205aa0b7c49b02dd05f6141854c82f712744c08f8102c5050e20d88470285002e005906682f3002c6e24177801644ba0b7c00b210505ae005898482d3002c57641658016150a0b1c00b0bf9055e00585fe82a7002c30141498016152209cc00b0bf504de00586048267002c621411d80162db208bc00b18d5043e0058c52821b002c5be410780162d2a082c00b1841040e0058ad28203002c5f640ff8016150207ec00b147503be0058c3681cb002c64540db801631ba069c59729dd033e7aa847109a50046008800f01b6049a062c845037902de05b88e68187042c17a40018016000205ec6d5181102b61e58d86811f023c61d885f1dd62184796408f8fd626fc42f8f2910ce3bb2044c91106820224243849b1e09022625394d280f334e474281311b1d01a60978dce808341fc85d403d8812597a009c00b16c5003624080828017002c5888079119e02b403c803d001a234c087975700260324044804103fa040c1188ae700d2023c6e480bd0c9204a400982db018a1a3429c8b44811f197c2a7844d271e02540ec81072a5501a601e8013001a032403c88d3008202b4bab8ae70cbe0fcc20b85e7046a01a43a69493011e02f65a685f91701023e1738b4480d3549407b93a7271e0b643ff88e7038605540ab9075121211bc0bd4041807a02b40878b610c92004c00680c902520b6c2d785ef022e))))) (q (q (q (ReplayFast.packedGroup 6 0xc249d741198a1a14740fe40c980e2036406441098dc20114594912721524bec0048019048e02c46588001021243e42e89370821342a4004801909561c348c8814d019303f44688a3c816312ac386919100e21f4c06a810d147a413c0a681a70002020e06a850d047900660048045215212ac59480b105da020c3e980d5021a28f470980b10dc20114594807125f609f489390a9095a12ac00482ed048e020c3e982e302e248448e0870d0d6e11fc00c82e9285a0c2406a856d042a07bc102820921f20324b4c87eb067a2c5c59e842b1655035682d8251054503262ec810901aa061a00cc01901fa047c51e82012c1609644178d9e81071c3484381712422146c05882e305d2002402291270dc21c3404780c90c6a020c06a823b05965b2a06ac30106764ac2064c51b0a16308a059c47f03de4142058c17124224bec13e8045224e1c343708fa10166197c064850b01aa43dc058867b0a8e190476f823a816303540b892110192197c091907d0162497c02291272422142c87b870d192a193c13f40d58e1a421a064c6e1215205c490880b30cbe12ac256870d210e3e843868071245e189c8e685270bbe138c62740b39f421c3405981a3210d02ce02291271f4201c4370801b016223a41b8408f8ba217541e14083a24e01c400d8e13016603f40f7864080130024000405385960dc2004c045224e1c348c890a9095600246bc8129095a4bec13e807116520854041866100a633bc09a83f700260064058918703ba07ec10380ab0ec655d41748fa128d24f940478b3f15e20aec583405381060114854844d0dc21c348c884ab25f609f400480790476014c4f590da81570fdc19d81dc81071b8402291270e1a464485484ab001235e4094807101063254009904f03de02ac320847f09c613947e586b7003604840f881eb06ea0b8c19d40ab808a42a425586e10e1a46440048013209e07bc6bc863b0156414484340ab81063254022870d232242a425580091af24bec13e8071003602ac0f881eb023211fc7d085cf237d02ae0098129014723541054083808a449c85486e10e1a464425592fb04fa002403c8d79025201c41118053003202c405980830c4e1dd416587e707be52bc837820a810712ac6bc812900e2020c0f981ef0419020e1e186411f86194c1f8821280a7449c3869191095635e409484ad00e2006c041805311c6047c09083c32c160bb41238f8719ee20bc89640538956421c6bc400982520114893870d00e21b8400480ab003600040299071010643e4471847e810715bc2b8822f11d5014e02280090002143428f80710156006c094870d0dc203ac66b8c9521d6019c00992b102c207ec11785711bc24602004c045215212ac256848125f609f4132870d232201c4594862f00d2093c434800901060002004d0a90236011489390a9095637540048e1d00a61c348c88d3f03324bec13e8069095a18bc594824f10d21204132921121f2028c39389df13c23f3c481815322b616bc2db8e05254e3aea051c199008a449c90890f90a1a147485484ab25f61c348c884ad0012032470e8b29049e18bc13e826500e209440af8cef0146035407394a320a245945b085b71d75028e18680690c5e2ca41278869025203b40518dd51a7e38741128159085238141d0802111ba259a0afc045224e1b84004921100e2057a0ccd2fb04fa0114893870d232242a42558069095a18bc594824f10d20324240826500e218b431b8171242211fc2d790f702a626944f080831d6a3aec37490b88107020c097819884a3416c3d987b51d99093e6ec8d43025e3aca0f7c70d00e25a320afc23b16860b2416180eb0e1a01c40f7822521f252bc0af423d8fa6043423f867320a10896094870d00e207bc105906f03e907f6828847e83df04a423f86731bed05c6854811b889a0002064c51f0001002697d827d008a1b843869191215212ac03484ad0c5e120413280711652002469f8d4310d2020c2308575026e26944f087270f5a1ecc3da8d471a8a1d54166878a8107147c08d8d4480134bec13e8045224e1c348c890a9095601a4256862f025212041328b2900123acc6ea886900960324702915b1202240c7e789e103b2054c39385750b0216bc9088e551d721474286905b19621672004d2fb04fa0114370870d232242a42558069095a18bc094848104ca01c4594812f1bb203244348dad004206642308575026e26c44db89a5122e24144f080830e4e00243da81712cfa376a0ccc51f1bb6046e3da872713be3f3c8fe815280d33a140348d388193073c865915f089a33bc07940a1926a29fa008c01303de004c34e8011028a004c0ff8209051a081446882a1117600043c4811b01923d848c386272a7e1e9c59a80a116ca09ac0cc8227257a416c0fe8b45012a239c566954f037650ac8ea825116c2063c127897483fb1e9c251823f1d8d0666264823c824f1ffc6c240ad84b60222008c0110236000203fc291223e0e0a008c2d5002209dc0a6401180260aa415081ff11760a3446883fd058e004409382d9044a07f43c480c924be3d842939187015a1e9c03f83d905564b8c83e837d214a06620fec2a108c2484422c829a824f0a841fe80e32c1900461638013054207fc15483fd002207f416f812708c24844b06878505a5049e00982a103fe004445d828d11a2) (q (ReplayFast.packedGroup 6 0x4342aa8098859709ac72182d51c8a0834165426b85aa3914058817f1c7e13c472341ed8b5e0b541358e4483730af44c341b38b5e0b5472281f10372391c181885d10c621a47278e4d1c7a06cc8b68e2f22ca0004275854b1c86000c0f68e4100ba0b420d9c5af05aa06e47228e4710ba393c4348e3d060607c42f5811d0002113432c81b31c1e16d47208709096e3d520d9c06106de06cc6ef96568373004c16a8e450b5e0c1c16a8e4503e200042a58e4309d617ac2d781b91c1e16d472084bd095e349471f804d004a09644c689050612426a0dcc2d51c8a07c4000854b0bd616bc1758e4d10ce38f41b7818b036221346d78e2f118a392c0f58dbd05e606e416e90e116010c260978bf71b790c1e72791e50b66383c720806f25bd0c0e69282d51c8a07c42f585af1c8e217443188691c9e393471e916d1c5e0a5493a804f00022b3c163844d1c7d0bf68ab927483731bf42d782d51c8a47d40dc8d25097a133c0018e4105f316d47ef8e0e8373099472586fd0b5e0b5472281b91c8216d4707800105f238fc260851f1c8633146c142f9804a014416a8e452202003472688fb0fba3d2c16c884e8373392c37e914d210e38bc6de82f303710bde4d7901304490ba6375886305d10b661a7837b05b10bbe0a982eb8b5e22ec8eb42e982a6441412742e78afa32cc7c0813685cb0b542318075087a136437e8e45232a1d1c726857d196626247e7813702c6219c2d785b51c7a3fec170c36f1c1d0b7e0bc8e4e858f009435f9171000223f427582c685b34344717427d8eaa09f2168d08500150b3e3da8dc0859b181c00942cbac1238fa164cbdf1c1d0b1e7c9825082cb40ac0b242bb839e4f5a159c185042a391c0668e3e856312c46be8e3f2156391a155c2d1011103162b780c485530f9ca4b89751e7e3cec9e28b9b16ce2d7c0c78819103a5a145b042a39ca609fa150c1711e2d0a763698e3884fb1c0c852427792de03fa02cc75300b109be13782771e06068c78d427783560664784426f9e2a3bec0588f10816b19cc05a926484d716d48f283851c810206240808084c312043914165890205920b1c48102c5054e240815284b71204221425989021112128c481088d04e62408138826f120409b424f890211aa11ec48108d108a62408464844b1204233421d89021c9a07fc48101fd085624f8b4484271c6c5a2421189422d12106c49d168901ee03d8b44840717dc5a241fd8a7a2d120fbc49b168907ce2528b4483e317c45a241e5892a2d120eec493168907662488b448393123c5a241ab89162d120d3c4891689068e2428b448333120c5a2418589522d120c1c4a7168905fe2518b4482e31c5c5a2416f892208420afc6ed04dd052620f8228818b19e406240d390f2034a0a3c2a127a904d624c8148824f12a40ec4121825e087208fc02502dd046e0a5817e823320d418d41098cb6049a02ac055053903d625a81f6817b1c0405e40e1854252aa06fc6d30309034615094ea819b1b4c47c40c9802e060a05ac6510ce65a142b38f450e12169423d800f059d02c624b8b44815f429c2b3976c81573a1474587b51d11028e76185b50b6638a2041c6fd2405014e70d8ec30b6e3aba022c69f026500662848ffc8013011437080710e1a449c97d90a9232209f4255801901463e84004814d0106118402982c32ce6037c164928b06e20c141c094af20de083cb42847e80a7020c0298045224e42a425580190e1a4644004814d01463e8464a80ab0406163415880f48157028c64a86e1008a020c00c90a90012118425591270e1a46440a68fa100e245342b392970162006c06680af0156083c82786408163068c8f64083808a449c85484ab00321c348c88009029a028c7d080711652038407180d90a3e147464a80831c1a1634058856f08fd02c63868071016243e2029c045224e42a425580190dc21c348c88009029a028c7d080710d6e014c00080e101c6034406c851d192a0acc2b886410b1a02c60f7958508fd014e38690a9095600648c88009029a143484440098e1a1b840228b29224e42a4255800901620464038801901fa413c0f784ad01463e84084846101921d5c35b847f09d2394c41f80b510064b1c029823a8193032432041198fa6035451e4109a09e11fc05986b709c6414400d82b10392051a059ce53107e1f7c96384e5297102c6051870d01661e9438680b3001203f405180b0816702cc00480fd03de1b84022904f224e42a425580a31f420064386807109c61d543ae92f30a4e11fc2b792971686039c64a858d041502ce00480fd03de1b84022904f224e028c386807108c202cc97980c98ace11fa059c7a5016323143d540ab83de083a051c009008a42a4255801901460004386919100e2147c285851b029a06ac07e80b30035028e00980010dc201148548b290012006405882eb05ca01c40518d092766105464a40a38e1a01c423f81ef0dc201148279127215212ac05587ad1652002400c80b105d6464406485270c8241442e880d92af6028a064c50d09c613940a687a12e02232410540ab8dc2011459491272152002400c80b105d60b94255870d23220424064814d01fa28f482781ef11b207d410580ab235a08ea064c00102121b840228b29224e42a4004801901620bac172870d00e211340f280c9023218d40f78161021a) (ReplayFast.packedGroup 6 0x3354951821d0d7a1aec7268e49222e144c047850b0a36390c2ce8cb1057901b60018d2505aa39140c287110dd61bb43748e411c5e393c255806d053645ea015c0031a4a0b547228185089a008400f802b1bf1016e4d2890300ae00040018d2505aa39140c2805b1c5e054c00685af229a0144720405b8006349416a8e45030a1134027852b0d36090c0408df905b60d3c45881cf0026152c1404057800213ac0018d2505aa39140c28e3f00ae016c01286bf200e3df4128405b8006349416a8e45030a1c44132927504f2064c71e40578e22000c16a8d251c8a061426c86e9006b3894727402ba196360a001c099000612c472084c91c8e1bac08682d51c8a00ac71e8869037100ae0158e0f0132000c2588e410992391c375810d01be390c16a8e4500da000471784eb00ba0b4412782e9132a39347e7815310ba393c1b790648057026400184b11c82132472386eb0072043406f8e4305aa391402d8cc305d226547268fcf02c615d444d95031c9213ac3da800a8007037c721809905aa391471f8057000612f472388690d7e218c42e8e3d1c9a393c8c68e2f0dda226c72484f30f6a00ac132826104ee2772015c2d51c8a015c04c8003097a391c4318e4d10d238f40868e3f02f637e442a91548007015c72082d50132037c269800305aa391437a86f10df2393c7258e2f050e463471e8867245a3932001c2d50132037c2698e4100ae215471f810d1c8639140018d83005613d401a8e0f198626444c989991f2625bc4a7825102821ae45b080ff0f5a0d7201ace3f01be390c6c184f50056026416a8e4500c206dc4c88f9304a20964363857f1c9a37e4000803502aa074c12b801a80070b5404c8e411c7e043472281b7132a3f3c0018e0f02c608a62ba857f219637e2001ce41036e26644a789951f9e38fc08680df01320b547228141045237e488c81810276000c0098673099908a62bf816283030514abc414185aa026406f84d304ca39941438e3d214638ba02bce3f021a026416a8e4500ae360c0a08e41030206e60db811b132906de0868229013106ce0338dbc83030b5404c80df1c7e015c6c1814109a6390401981810df238bc143854c8283043406f8e4301320b5472284bd1c8e1afc09c82650002054c27589b1134a3e4c4f0825b043a15f4167413980ca446202bce3f0302043406f8e4301320b54722802b09ea015c6de805f026a15fc6fc85ad04ca04e425e8e4721563e4c4ed821d200e0af43da86e91c9202a472741399c7e060402b8dbd00be0b547228099021a00ac06f8e4309ea04d42bf8df90b5a099472084d31cca0a1c71e8e2f00ba1be41278999129e434465b89cb069e0b6c4fa8e0e826b050409c405781be390c27a80b9021a02648dd813500ae03f43d68e41097a391c15e87b51c9222ec0db4181821a037c721809905aa3914094813f028a36f46c184f5026a015c72084bd0562391c4c487b51f9e392409c857d1b75015e02b8165044904d606f8e430132151409a8e41097a391a08dcfcf02a504362d7811b0219052e09b81419f020962086c1b305aa037c0a08e3d0296383c0368e2f0b5e000c08681811c821bcc1178e4a8367052c7078099028238f406f85af000612c472082c9215d06060b780df0b5e000c72180991c7e06046c1810d1c8212f411781b91c8d04360a08e3d01be026416a84631cca04320c0c16f0296383c0a08e3d01be16bc001805f05aa3914b0b93311bf20994147917d1c8d05be42a81b28297026416a8e450b6a390425e84b123ca037c2d797288283037c2d780031c86026416a8e450282390425e84b1045e391c71f8e4b057a21a40c086e7130e37e46c196171c1e5cac8f2414181be16bc00182d505f2391206fc09905aa391426784b70986391c7208e3f01be38f40c08df9029605042d985b502de393c70790732c41050616a8e450132133c72380df1c7a21a42618e3f096e39043758141200e09946658e2f030237e401a854c828302642618e3f05aa39142678e4701be38f40c08df9006a12dc72086eb13b2404c127805b00ba015c7078e2f1b7a05049ac91af048e55c20b7c2d51c8a16bc2da816e81bf052c06f800082df0c4c707410d85aa39142d785b5059209aa06fc09909d6133c72384c31c7e1afc25b8e410dd60b5472280df04ca02341418e2f02de393c43d810d0b5e16d416481b31c1e45f48f9410d85aa391435f816f1c9e21ec02e86eb049e26444cc89971f26253c4f0825b130243444eb85751bf20d3c72683392c8e22f4a0440df89d602642678e47096e390437580df1306404c08682c9049e016c02e8e0f06d638ba164c2d51c8a16cc2da82e11c9d043604c84b71c820b54722810d0b5e16d4135d2ff1c1d043604c84cf1c8e12dc72086eb049e016c02b8e0f13e636f206fc099099e391c2618e3f0d7e0b54722825b130215d42be8df91c9a0ce4a2a409985aa391404c8e4103b2391c0d58e430fa20b5472280991c82037c0d5958f1c85037e16a8e45013239040ec8e47034638fc65280df0356390c2828cd503da04345b041ed8ce63ff2086c2d51c8a026472081a31c7e00e40d58e4303da0b2204cc09900ca0b5472291c91fb649248d18e470d5608341658e3f2d0a178a04cd1a304d6390c8cc8e4b00ca0b5472286ab0dfe391c1068e3f0072241c22e8e490f5e))) (q (ReplayFast.packedGroup 6 0x38fc02d85af0b6a39042558e4300da049c2ba8e551c921aec3da815f229a38ba036c04d030a016c2d88279135e26dc48e890512d20654990839f073a04bca31405ba252054a02bc0031a4a011c71e804b1c8e09e416a8e45030a00ac707804d1c9e47941aa8153135e26dc48e890503360014006404b808e38f40018d250056383c02682d51c8a012c72791e502f20d54720805702a612bc25a89af136e38fc7218f4b123a241401280872cda066c84d8e2f1bf2053c098812f00e2360c6de803b0965015e16a8e45000634940158e0f0096393c0bc8e41008e38f41aa81f3042a390c71f91ff22b2360c6de812b215238bc148838304da32d408085571499012e0238e3d0006349416a8e45009609941368e2f00ae077410a8e411c7e20e48744057800634940238e3d009609b471782650dfa0b547228cd510f202042578f91201238fc1bc802505ce393436887dd0216016c8b3404b809621e456b404b808e000c69282d51c8a0a440368df90096015c159404b8006011c148830b0102012c2d7914c81030b5472280031a4a00ac707804d1c8216d417b815280db000c02382911a4a00ac707804d05aa3914010800100ae0c2c072800d12023f3c09b82ef0b02393202bc0031a4a0b547228cd503e6077410a8e431c8238fc288850521ee328a023c0031a4a00ac707804d05aa39140238e4100ae37e4010815100da06140f982151c8e390c71f91ff22b21b4c6c18dbd014a04ac04091e304ca032a040c0031a4a0b54722806d030a391c10a8e3f03e6390c8ff8d83008e39048ac8dbd0256015c6fc802b1c1e393c8f2808104ca0a140d2835b1c5d020616a80031a4a391403681851c8e07cc8668e4280db00ac70780571bf2000c6928021008e390402682d51c8a01b437f84af096a38fc721857f026e052c4db84f3120a3924390800c80db000c69280571bf200840238e410056383c02682d51c8a391c0b58e3f0956390c03691e5011e003448089031f9e278409b821d0b021ed415e8e4d04fa3922036c0031a4a015c6fc8021008e39040158e0f009a0b547228153135e26dc48e8905261a02040064057808e39040018d250056383c16a8e4500ae391c0c2806d095638fc01286bf013247940a989b11f26041c128409980ae391c16a8e45000634940158e0f008e39040c2806d095638fc1388e2f05ce3934026808f22da45c42d7811b120101b600180471c82015c721806d011e391c16a80891e56393435e87091a4a39140c280010132054c2d780df1206278410e92a3057a1bb488d8e2e81bf000c6929321025e421c6de40998006349416a8e45030a00ac707804d136e269448289e1001a087400f87b51b06147c724408f84ca0bf2036c06d0aea000c69282d51c8a015c7238185008e39040158e0f009a47940a989b7120a023c7268339030e073c6c1801f0262426a047c0031a4a0b547228e47030a00ac70791e502a626944f089af13fa393c37486bd10ca4a8c040c34f04ca0b12036c0031a4a0b5472280571c8e06140238e410056383c09b89b11f26437c71f84ab000211345b8887b110e391c72686bd0006349416a8e45030a00047c990df1c7e113408e88c11c86393c8f288d70dd21f5c5b58b6f13a24ed415e87510f41015e0238e4105aa39140018d250056383c66a805703e608541598e431c7e1b4cb3f80430a0a39347fc845f1c5e15d42c892571c9e47943eb86f706b6055c502882880af011c72080031a4a0b5472284af096a38fc721802505ce3934368888b00ae016e2ba809880af0ce40018d250056383c02682d51c8a205c3ee91e502a626dc482909b026247c46c1404b85aa39140018d250002039432984eb095e38fc01286ff19aa04d45bc857d21ee393427186d10fba1ada023c0031a4a00ac707804d05aa39140ee85b502f2054c72789af2026093c37586f91c8e38bc43f836d050a44fa015c0031a4a011c72082d51c8a015c71f821509aa00ac72381790002393c2a5806c808f0b5472280031a4a015c71f82150056391c25a8e4300de00940478d830262011c02d909a808f020413280031a4a012c6de802b1c8e1bfc0278e2f20623354037930905c60dc402b82d51c8a38fc10a8c6d096a390c0478d83026213d401280df022245342d794b9026a011c2ba857d03a2393407d818681bf07ac03780fd00023f2c7ca408f85aa39140018d2500ae38fc10a8025011e026609b89b11f26041c12c408f85aa08a4722408185aa39140018d2500ae38fc03782150056391c25a8e430102360c97085af02a626dc4829321025e06ca040c21502624c8402dc9011f9e054c2d792e080af00ac72380031a4a0b54722805b00ae000c692802b1c8e13047218131025e06cc6c1406d90f2039202bc0031a4a00ac72384af1c821304721805705aa39140008179264213ac72788fb11fe24047a5896f1f9e0b6409081532ade36f202bc02b1c8e000c69282d51c8a015c02dc1dd23a2390202bc2650056391c36980031a4a12bc72080571c5e09b471e805b1c9e078c5f3405b8006349416a81791c89015e0158e47095e39040018d2505aa39148bd82de8057000c69282d51c8a1c44015826524ea09e48bd8e3d1c9e454c0bc8e408057015c0368001010227644f08f4b0056016a040c05700da000c69282d51c8a0614000844d0e22) (q (ReplayFast.packedGroup 6 0x7e00686ff0d9e223c86c4019803207cc0588d3a803334fc10a8e94801b001401a800d03ba068c69d91ff1a2200643e696ad03c2144c447819d184e2f846a585b3002215842cf8c7d176a030451c4019801a077401a81a31a7647fc00280031a8a0b4c44781dd034634ec8ff8d11056e306a006c035000a000c6758d3d042a3a4c36991ff1b26003443f91e30dfa309c7b6921f04ca0a141698ea92b223aac0148e690d8a04143a989390de646142a8855711be0d3c47680cd08ba08b43ea884b109e194400781fb0cea07e405a400d842a3a4c00280031d5e0034b5681e10aea010c70190cd04ca226c0168eac801b085474991ff05a65644447869f020900160018855000a0034132828f050a00d400f804703ba085475780191cd23a4c37b91ff243e364c755889b1d52564436280290ea6461449c881b11bd011e01a820310aa34bc69e8d4b0892216469d8d4923fe487c6888d47008e226c6a240478df2017436280290ea624e47a5954d1036090a00fc03510aa1bf40238d3d0346007c69d404790aa1bf40ee8215003e3a4a01ac0351a7e07747514035835607cc69e400d90aa1d34006809f0002155401a91e314ca1b3caa24035801a027c42a874d0002155401a8eaf03563aea01ac00d013e21543a680010aaa07c442c80350356068c75c8e95053a424401c9115013a425402f84df0bc2303c5814035813e00042aa8ead1d46424436880b12ab61c047498eab1cd200e404e909500be137c2f08c2d1ba5003600681f303ba4334751400d9a7a06ac00640199d5a2164757400590aa1bfc00290e9234600640f98215219a3a5200ccd3b016200368668d3e800b1bfc42a800304ca0a3c14280051a5e003469d80b100621b2c69f91591a2a1f443a286ad0d9e1b446a28d4910b2352c00c802b1a8d006637980550ea6251c4a787ed1955003642a90e30f5a003487e8d452352345400c80218de6015416e8a14801b215400686ff20fe344468a8d79014a252400cc29d1a8d003687191ff22b2487c3e68d111a2a351c6a280291e9a0152002c28510aa07cc10a80051cce0084735400584ca08540f986ff10aa000c0068e9522b21f446e8874523be1ab43678e9f10b23a8400c8d91000a00ae457816680331bfc3e891df1d3e2164750885519d2080c0f8801900020cc45b585090b9e1a4a00cd25700020064a97400d80061bfc42a90e30da60a743d687d10f963adc75a87530d8a003401f845d09d646a46ea8055128e27943b5400d80063654002907f1ba9001664988fd11f63f947a5802900aa3b32001c2d51c8a000c692800510aa00340c281f303ba08547238e431c8238fc010c6ff003f1f440da400d801a00140018d2505aa3914026804f00a2383c7178e41003e38f40c58e4710ba00d200fc0031a4a013c71780511c821c340268e0f000a215416a8e4510ce21847268e211c9d0036009800505aa391400f8e4f02de000c69280210aea058c4d7901321e20032010c021001b390400080031a4a00ac72384af1c7e009425a86ff05aa3914002801f1c9e216472688611c7a2154275804704ca0a140068e2f11fa23ec37b8f931e96096486982430afe383c1a78df902aa01bc0d682012c8d011e3298e431c7e0b5472280051c9e216472686d110c238f40b78855000634940568cc70f5a39242908525023e04bc5b08dbd00ce4b1a010c2d51c8a001400f8e4f10b239340158e4702de000c692846321e200044c9899909d6152c4b789051c86135409084511b7a0084132922d1c9633145b08d8300ce1782010c2d51c8a001400f8e4f10b239344308e3d02de000c692800d004237e45b0833920c6178200fc02b1c8e011c00f874111a2040a00fc0010056391c37e800510aa01b436984c1089a1d1c0098653003e39343ee90a5102e138c45d827f07f2149c8eb92510ce641441d28fa3039e40e200fc0031a4a015c72080010056391c03686d3089a1304002816f008e390c42a86fd0e8e13ac16a8e4510ce38f414282251c5e264c4cc898f12de253c4828021003e048465b93211bf2360c6de82db02520aec87a406d8006015c00082d509aa016e2a5801280af011c0158e470dfa00140b788550006349416a8e4519aa12bc71f80252202003472689010da21f747e786b702c615d42bf8013102e37e445d865507f20ce48eb92510bb2234487b807f0ebe0dca023c02b1c8e001416a8e4504ca011c71e88671c9a46541cd8072808f011c720800109d600ac723800502de015c36984c117ce390c3d6822504ee264a02bce41000a21540018d2505aa38fc26a87d105c9011e0158e47000a05bc0018d2505aa39142578e3f008e3934659857d009726247e78162808f00ac72381e3232900ae002800305aa3914388886910ba38f4727802b011e001416a8e4510ba393c015870910c639343ee88550006349466a8001058e38fc36e957d08a2004c271904f21ee22ec424402b85aa1c4400181330396004a002c0031a4a0b54722802b1c1e01340238e3d0096391c14d818504f2015c002834f06a238bc7c88e410b6a0ba456b88731c9900160018d25008e38f40258e4704f20b5472281850056383c0268005001a23ec4808f4b1f9e36fc0a98e2f0b5e16d48a68e40800b000c69280471c7a012c72382d51c8a06140158e0f009a001400f80251b06) (ReplayFast.packedGroup 6 0x2a5459a867107ce4d744ba8f3f1e764f149488113031e2064047c05316c1013e0098b69009e19d404740418dfe010208bcaeb15d22a1c57882d715b9044600988bb020d043637880c8811f108c04741098026194c37d81cc820f004c5b48205041207fc5588671152a2bfc2bc8b34820b56540094103840a004a080c8d7002503fe7038e090b66380a07ec8bb002501f603e8012808b004c34e8045002503eeb90801281eb081c00940f1827e39ba023c74d002a1d1201fc04701e200fc74940ef800603bcaeb40f1808e00fc10a8d3c81df099c1398d2e81cb34dc9f78e6e81bf02246579274806b00d46a081c91d49036e69f8eb1030a00d4a978eb281a7399c1348d3a819b34e49918dce81970614753406b80d63f2a064c1650479031e48c80c721ed03062b79592816b06140bf8d3e8163350c75981f31d7902be44d82a2814f07cc0d580b11aa902963a680151ed901fe03f80a51a1a061464e40a583e605fc650407f80fe327a051c4070a6d028629386270a4a4b1c271957d2b25023eb6c80150e99021633684091e6e4a42037c06f002a38e202ecd8f1d0a04b46e740059a5e000c93a82671a72224c0028d4080a7028c02940318ca6461a00cc51d0fc9005600a86d30e7a027400c82872152023a00cc09d00321cdc39e873b0d5600c48d18e5080631b5400a8e4300321b4c368826500ba251c7f280311d29017600c80150da61cf439d82651d0a3a547358ea3034601744e590d11d62021470e834f1d7617347fd408f811e3a52018c0311d0a0c5475c409980ba11b202cc0591dfa355c0ee8ef280b3016410a81a71e1501666b081a31ad5006614780150daa1b4c368873d0e760994001809d1d2a3ae400c8ced1d62023c34b8e1d014238142c980990da60a3c39e809d00320054758873b04ca1b540018e950da23ae404786971c3a028470286b90e6e1b3c1428eb50d5614942e481cf20fe54bc23d8ebb019201649eb83ad201a5664b74820e8143160c49f409d8d3e004a023c0471d4901667358c0f00b23ada04cc6d30d5a1aac00c8eb11a7e069c751952f08f655842df408f9a7e069c75140158e6e2d9439e81fd002a023c46a80fc811f0a7c00ac0130e7a098c0fe852d0e76005453386d30d9e1b440478a770caa116406896ff1176295452f8a4514f239b44bb891327ce504c078959916c1023e36986cf0da21aac3c98cfd23de149431f84e514fe3d8406896ff29f6045c530869d08f629ec3f8826e802b1cf4131852d0da61b3c39d8015013231da00ac52d0da61b3c36887370e7a1aac86488bb07960f3c7b4801523461a740364015802a08fc04e40158a5a0bc494e9573050a034c047801505821ec442d8e8c81330264292409d9d3a066475540998d3a0514036408f811e06640e48d5c811f3be40fb8d66810f3c64057408184320ee203fcd0b0306343a03ec69f0111005600a8f111ae6069c7814015802a3bec0e48d5e802b07dc00a407387ce0caa037c7c50e9901b600c8e971d6207dc6a0406783fa28d202fc8d50025015e3ee944880ab22ec5b4404f916e2da2026c89b19f9012683581231bb9011e6a081a71d2d00fe0ee81a31a7500b632c96f88053075c2924023804600a42db85b91bcd00a64168db2804737a46f985b51b710086075820a803f369468981851b4d00566b481991ae5003615682a701d90016006952f0b5e00340109159003e1bfc002800308f647440078049005a52dc0118d3b1936325c6a28d151a4200c436580151a3a15fc0a88157136226bc7c9891711c22474225914102da0294053910b032e13e4188831912da102c495401580461bfc23d800f296e34ec36590a91a5e47446909159002a00a46a5803f1a92222cab640299a5e345443f8f6d0f8e351c17982dd01de30d42a8815d1855005601186ff08f6003ca5b8d3b0d9642a469791d11a42326400a86ad0da235242be8029008e00fc6a590f703b64f5a01fc57d06b61bdc3eb886513fe27dc3f940299a8a34ec4358d1109f60adc6098c1f0a52476406d40238dfe11ec00794b7215247442d79159042a3a6c6748dd11cce008c134803f0d5a01346c880291276324a026c6ff08f6005402390f70a2e0002023c50909d100fe43f8e671ba23db43e382f31d3a0b74583402380463a6c70c8e671d421b14134835b0dee434c4a3894b1fca266c110886510520c3474f87d50da2222c40b402d801a1bfc23d8049215247440109159003e00142b3803f008e4274b42802d23fe168c44580e4805b5a142ba85af05a600b40b4800300460adc9b38e711d9e388c095826900fa40d4869402dabfa36346ce802d1afd011e002800d004200fc37f9257008e1f440c84047842a33a40268000807f1bfc8e89159193200fc43f9257008e0134027929701ea0424425404fa2b2326437f847b002a42a4027865b21ed013e6978d151f6a13a46a382f30d5a0b740508f6d0aae03ba026c87f0ace55047fe90910da21f7427182931ed9011e10d9576807f5a1444780e48043007c0068019007e07cc6a286d30dfe223c3a2874b053a1eb413282851a8e34bc010907f1a2900fe006952f0006007c00c86d3001a1bfc002803f2bb60b4c447874511a2041201fc5af19da0064369803f244a3fe422f845d2a0e39ac2ba850d23a243dc70e8ebb005b055c869894f136d)))) (q (q (ReplayFast.packedGroup 6 0xb540678178805301cc014407d80b601cc37f84af0daa1adc014c4e30d22026cae44009801e016c13282d5001201f401483270962063400a407d995e187404440298012003c02d826501c600a408d87752c261c3407882f28013099403e82d50012003a03ec065194d002602d8089001239ba036c6b719ee08da007c2d504ca053c04f800f00fa42a41328d7d0dfe054c36a806d219a03ba036c00f1afa0b54036400f84ca02d413280d9001e144c16a80b0801f003c04e87d302bf03545b2400fa152099406c800f0dc249d2007d197001e005c8db80dd2152099406c845f02be3ff47f38c98816b43a40808cb4816302d405840d980ca4692003c1c3000e03640de4179a23202220bac175000609cc13a8d4282eb000c9f88d3880b3135402c40b5816a35040c18eb082df0274742416d8ae6052a0b5c6ff008d058e35793b881eb03d454a40138122004cabd902f044e2d92053c2cd014d05060a081628033006401f86ff0d5102de0a2813f016d05a60f8953482cf017c105406780ce2d920b2c57321f1058e166807c82bf138c27286b708ea006a043c2cd01ba021a0aecff10415056622780f682af106c152415587720e1c1db40db8ace056201ac03501b5054e3a481010e95045eb698116829f078c00a40cb829e054c0ee80ca82a734f40ec8d4282a308d400a414f9d7a35040f28ea48033006474c8ebd042a350a053c0dd0146171a011c24d0045016602c80a700b2053c6ac81991ac5053e02c81c903ee3bd2015c0dd0c764b1c3ad802b0bb905368e78cb8829701cc0e28f628283037402380a518ad03066f681851a2d004e0608012827b07a400940a18142004a09bd72f002500c60188012826b085c009412d94ea004a093d5930025047e0f68012823b07bc009411b8466004a08bd68500250456b1780128227167c00941119cea004a083d565002503de83c801281bf3e7c00940dd8ce6004a062c611002502ce30680128147194400940958cea004a048c67700250216464801280ef080400940738ca6004a00ac01516c9006600c8e970422350200cc185041a34ea00ac0131176004c00a820515290056009820904622ac400980010aa6005400c8b69020e004400981c700e62cd41468acd16ce0aa410982030d3a3af2039cb350026104c338800100e62b9c73680a312ea063c79f8f3b25564eb412e88a90f1a42a412580911032035413f8673052d0066008801304122cd400980190002154c00a820503fe0b5403b8085028a52645668d37071201cc45d8b69020e58ec5584085809e2b3203bc0131176004c5b4800105aa00542a980950112113c228801905320a540ff801111d22ac411d8113066e03e497a851f0f750066009869d003100be1cc83b9044d006600c809500ee00bc00980150002154c10488cd0109024615f8174810b06ec1db8226805f004c03b80190116025401781071de219d473d402f802600042a9801500ee03543b1802f003204fc04580910ca603dc20d825500360bd404284d31eaa07bc059827e810b004c3b1802f0002113c08585710d2a0f0a03bc0130032022c04a8091002a00042a986530f5a1c1c7cc932f01ee006c03b81cd018a3d5203bc013003200042a9844f00ee051402a407780261eb445d8f6a80ab004c383865300ee08e435b40198026005400085530ca61eb4044813308a2113c0f7870d229a01c48938055003244cc2b680b305da43e43dd932e8033004c2a986532c261adc3ad80190a4d0156009914d03de005400085530ca6035428f850b029a414470981070ec23e82027c26501bd010640e8084802b004400988bb0026005402786fb0002154c32987ad0f423eec3ad813d0a4d0056009804f0df61e3402082d50002044411885530f5a081410480550e86005406e80fd16d21e845588f6b055e479c95584131282063c50e8a1f141e178449b88f7022a0f3459c411580e610c206ec01300021eb406e405580261eb40008041009e154c02a80dd895e22ec08440558026013c02082d500021eb406e88cd202d013e000811105aa010402780dd2a56015206ec44f0d9e045202ac0130222015417987010d2a013c02082d5000203dc2a986530f5a1adc146933d012a1eec12484d501ba143400d930120d1045600985532a8a135202ac013009e010416a8111046200042a987ad01f204fc26a844f00aa031c041891916d22ac4089d0991e82044a063c69500250156009869502220004a95801305aa0004020804f0aa604fc26a844f0e6604442288e13022a574435b85710786015400980c700821ccc3a18001009e04fc07d855305aa135409e80f9040a08c400880e11562325408b8ccd290256442d98b60818f004c0208001009e154c16a813f09aa113c08884511c2603e411886530ce615bc82885db09c62064b0f8b69199a2ac2027c01300820b5408882310002154c32986ff095e013c3398471023a04f4ae88f9f0a4a18ec36780c702362da208ec0130082044437f804f08e219cc6be80010aa6194c179814d01ba4c0408e8b69018e1d8439e8f90823b004c08886ff009e000402084711afa154c0a680d90ade0b54339823102372ac460389750227004c1048205152a5c5459a404fa10e4534179404180261eb402086fb119a011a020c0130222010410482050f5a013c16a82311562) (q (ReplayFast.packedGroup 6 0x994014401380b6004400484eb04ca004c3838253000e00a413280130e3e1c9405e84c5000634c41398e851d063a040a68120805305f46c58174804b099405e91f52a8e000c13993cd1d09008e20d8e6f01de0d4c17886d50dfa042a00bc01d0016016c008800909d6099400b80251cde353407786d50e8e1ac437e802b05fe3c8c0a4841d004604a4097804916c9008e02d8017003a00242758023005100ae0778e6f04ca0e649fa807900533a0c0288028804b0044004805b04ca009499e86d305aa0162014ce831d0a04347464025802e007400580110012016c275817d02ea00940ad805116ca089c6cc8279017604c40868ec6804b09946578f590586038c075815c802f004400480fb00b609943928013224204440598f99202e015400b817d10fa059200ec01d00472d9c1cd8b34803b004469c401384ca39bc91080ee801709940dd801300b6004400484eb04ca34e47418e8500a2002c74686f1019201e40348b65044e1ec49f48e8b013603ba005c05b00123a0c0088d3909d6099439280b3001613140148e810d723fec01282511d22260c37a901319a1002e69c80511d0a05d47378e891b5202ac005401384ca06ec02d8011001234e47418e8500263a348909279202e39ba009c05109d61bc4064812f16462d9c17d8afe80230b540f1801101220994011809f0056460c01781f5083a3cbc1e586e500c64d8403b81c100121e9c00e8a4909a6025c226844f02be0f0c2b985e10026046443d806d1a6d004e2f081bb076e004a00ec01d0da21b3c97a401d84ca0074041808e805f09940318023013e002485691b508a203dcae4863b006602cc08284d310f21bf401791f4806709940318023013e00440159183215a11448da95c909c603dcb10811500c2329c03b81a100122d8497f82d509a600bc367872f0106226c07f8789113e42840408d05024a0e6402e4023846200460f18265002200dc01580630012008c16a84d3089a2d9400a9361035e15cc0b38073037e2d840298033022232fa019c02701a9008e132803704ca004400484d10046020c047826518060054856402389a200ac1328063002201d435586d10d9e1b5439c815921c24464030808b03022d840118849010a082c0ea8081069209341cc80cc8047099409d802b0012008a008c26500c60024008804f05aa00dc01780330d9e056467e91b5024d00ce00e8083236a4474ae4402f82021cac39a804a80230b54132803700be0a34004826500c6134c524844f007200cc09f808b002232bc08181290056019431d856f01b6189c05b83cf0eb21adc03885e100fa2adc7cc8bf3211600bc1cc817680fb099469b889b010101c6385889b291e01c2032c0dd04ca049c082831f066634da019c26504165994004826500c629242a6802b230600cc26940398012099403184d3149200ac09d8145211e082c2a690db006732bc126825e8057078c00a805f00ca00e413280090066018c04f93610a9a025c9ac84c7089e0bcc0308ce30f3a00ac5b0807d00a500ae179844f0f3a338c004807304ca03742f0802b2af6082c05482a50a4e106c0758a13195e18c469b407d82ae214a038c26507720392032c2650012018c019806505aa134a032c265006d00ce031804f0065018e0a8805b013d013e2648037829e027a019c033005200dc17995730e02106c06140378276572431d84e30d6e1bf488684d1020a2d847ef805280671b3c292813b2232018c179911300c21b3ca5384d10e6a1ce40158953011d00a6671879d0211007604185e0801f0bcc20d82f107b20ab47af96428013003c019844f003a016c03980090d6e138c13f85268013003c386803304ca036400e81e30052002493a403384ca003c00e81e30052002401b870d08e600cc69b805b011203dc132828d08760ee444d83f9010200542d640338e1a00ca01bc00f003a09fc07b4033897649d2014c6ff095e037c07b84e30e5e47d2013c0c707850076132813905aa009c00e8037001e016c1328089089e147c3e98ce32012013a013c00f001200740198029002a003c02d801d0012019401980890a1a425c132817500e649d408e914d00e21c348049219004e4144abd84ed2766082a019c26500b612c425d8033028a0aaa032c26502720192014c0b30051019600e80090489007602f801c809701cc35b81890e8d007600784af0dfe00dc004805b00e6007435b87710d21007625c84af1afa016c13287390da21b3c39a8137294e0194077801d25c20054a7d81cf03aa020200ec05b09721ce436886cf0e6a04dc25794a700ca35f413280ef09ca1ae4238801d076e006ca1581cf0456061a00ec5af09d6007400194a91ce6034c2be804b04a101962728d7d04ca45340388f912d7201949c2954701fa47e41cc8b65279a05ba032c01b28560c140e78147030d00de007805b00e600dc03286ff0eea1a4409a86b680cb038c132807d00ca4cc203ec037001e016c16a8088806f01cc00780e901ae099406c84af0a1a009c0048029a29a49d2013c0dd08e237ba004c265004e003c03e800904ca32bcb4a8f60804f0994007807d0012016c01486ab08de11cc8e280b10ec6026c01380df0c76139416a8089006e025c91e88e727de08c41808161064a0d9c0d840b180b603dc16a817880530994007805b005201f435b86db01ee) (ReplayFast.packedGroup 5 0x18ec2b7856d031e20642f0846f08e20004059805b00c609fc073803e80d303f45b4402b802a00ac07e8bb28057017400a802b2b9e25ec47989751e763cfc1f2867110ae01949e2909900d24a449558b9d0ada063c07c8b9710321e34a038b9124da00143b48ba68087077c04380b30a5a03f400095cf12ea3cec79f8b690ce201949e292910ade15b40c788190bc211bc238827f01ce189a01bc0f5002b017c00a402f80ba004c1504015838e077c00a400f80b601cc0c3822b001e09fc35b84e3005e01f481c400f816611bc01b88b10086003a02ec28d16cd012e40c804b280e0ee2013c08900fe004c047802700e2138c035801f00f2030402c87fb0e0a0172010c0c70041023e063864080d7053c0354067829e078c033408d83c605aa045c14f014d021e0a78166810b078c817404783c6011a006c14f0019020e0a7919a802707f4009408183c6029203ec0c720a101ee063957a80f337ac0094077829e300203aca59002501c606390f880db4a340094069a016004a032c0c7180d018e0638c5e80c302fc009405d83c61e8202cc12b002501560f18b64800f207c003405383c6254a028c14f03c6159c0538140803703a406b801b25e205ca027c44d00b64e3c01b87a9023d012e1fc82ff028620ac05780e080933e2c65c403f80e6028200ec5670039009608b80248077078c056403983c608fa01bc0b31f6500d606293a48067078c5e8402f80e61a42015c1e3175d00a60f18162804b0b34096402383c61d32010c14f0146159c5ff401d8122052c0874019829e093200bc14f1fd500560a7820a8023024c046801a8013053c07980090f46282a007c0db024d002601d950d01d9001e86890bf01310016132800900220b5402f81e3000a016c07d805902661b4c228801302520a343928747267a001caf28017076e00546578019001e048c126824080330edc048841d02aa4e240cf81a902d900561db9433002a10747f8934d02a900560948123004235e2009c1e3002a28d2002c14f146a078c132802300223c6416a800900f62d94012801900260b5400481e304ca00440118f1900f62d943a680250226007436981070e921c04002402583fa2d8404e8d751ad616cc6b0401d85aa0044004803e8033078c1328023003a017c16a8011001200942898018804b3c642f08113029e0164a67820b03d635e2009c01300b1008e004801105aa032a00ec09d05aa00440048059171a004416a80090266078c132808700220b540048034802f09941dc93f301dd004e0898105299e189a005c0951cf5001e00e800b00b6004400480170026008c12a8253000e00a40128b648053))) (q (q (ReplayFast.packedGroup 4 0x1e02e828d003a0234040801316c2044c003820316bd001e146805d0026007403780810016397416a8b6900ce011c380802304ca023478e8f0b000e39f2009c28d00ba007403780810016397416a8b6900ce05a2005c28d00ba005400e806f0102023416a8013003e044c5b081f11e3a20744108bd500162f0200fc01500ba0b540098ab304063ac200ec05d002a007416a8055000200bc039820303e22acc5b08567011603f40138044803b017416a8055005e080c5af805d05aa019c02a802f03e22d840b8800103820084045811f0a1a00746b6801f004a01646f64033802a2ac2009c015002600ca018c05b018a113401a804d0b51005e00b805b0166114403b84c9005a035c03892f10ade178403d808501a900b601f803125e10066146805b01660062015c44d00b6031410f400d902603443ac80c5089a5b5c4da802d001a37fa010c28d059a014200cc44d009e5494010803a802b00ac00a8a9503be000457382b901fa00e400c925916d100ae02e828d006e010c0158063037e2cd4000805500ce03f420383e52b9e05c45b489750ce2215c03689f11e7e3cec7a181e716462bfc3c6929101f2063c20d804b0079018e00a8a9480872d8402e8b3507ca0104034402b966a02ccae789751e7e3cec021802b00d219c403293c52522) (ReplayFast.packedGroup 3 0x10241f3843112ee48045af40158066068454a40038066017c0038b350006068454a83e705aa03f400a878908a248ca001c05d00be00cc5738b350006068454a80fd16d22074204881f16c201d4591864d027a2d7a001c03300be000c59a8ae707ca068454a80fd16d210249ae93df00e9000e02e828d000601545668719000a00a4765400380be00cc0d080070006114454a8b3507ce0b5407e801580ba00cc0038b6900821e247b08b61005a582c00d4003803a099415a800709d6000c00a8ea0803b017c02e8223166a2c441cb8e9105aa0a241458088802b01242bd4013838200ca005c28d0fba205c02b86d10111)) (q (ReplayFast.packedGroup 2 0x3f400180071ec20ff40028019089a475cb954005851a000c07e8f610f120154002805323ae0352002c28d00be00cc00180fd1ec21f743c48055000e001442586fd0e12579400b84d2800b00cc02f8015000603f47b087dd000a1e245b481a1000e06a401f80b901ae006c563800f04f650ac008800a8037) (ReplayFast.packedGroup 1 0x404e82d50066068407e8b69000a000c573805f152a018400d8b3480070a34019800501fa06840018007005600c40048083109a0034b2240058026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41321 : (runProg 6 (evenMask 217) (s41321,get4 s41321 0) p41321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h64 h76 h80 h88 h103 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have good : Claims4 f s41321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2979 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z813 80),Z3854,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1553,Z5408,Z1553,Z1553⟩,⟨(R Z2266 u12 12),Z7216,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z164,Z3088,Z164,Z164⟩,⟨Z1019,(R (R Z4882 u39 39) u103 103),Z1019,Z1019⟩,⟨Z1818,(R (R Z5819 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2435,(R (R Z7633 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z308,Z3355,Z308,Z308⟩,⟨(R u93 Z1286 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z6546,Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z7744,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z505,Z3620,Z505,Z505⟩,⟨Z1409,(R (R Z5051 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2152,Z6946,Z2152,Z2152⟩,Z2776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3009,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z907 u17 17),(R (R Z4733 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1593 93),Z5500,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2299 45),(R (R Z7337 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z193 u76 76),(R u126 (R Z3209 u125 125) 126),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1050 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u49 Z2490 49),(R (R Z7650 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3430,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,(R (R Z4993 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1971,(R (R Z6767 u24 24) u88 88),Z1971,Z1971⟩,⟨Z2650,Z7805,Z2650,Z2650⟩⟩,⟨⟨Z551,Z3689,Z551,Z551⟩,⟨(R Z1439 u12 12),(R (R Z5149 u39 39) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2182,Z6985,Z2182,Z2182⟩,(R Z2834 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3042,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u17 17),(R (R Z4750 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1732,(R (R Z5664 u39 39) u103 103),Z1732,Z1732⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7503 u24 24) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z262,(R u128 Z3296 128),Z262,Z262⟩,⟨(R Z1121 u24 24),(R (R Z4938 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z6182,Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R (R Z7669 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3495,Z386,Z386⟩,⟨Z1353,(R (R Z5011 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2051 u39 39),(R (R Z6822 u24 24) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2673⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2219,Z7085,Z2219,Z2219⟩,(R u128 Z2868 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3062,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u81 81),(R (R Z4830 u39 39) u103 103),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1763 u97 97),Z5757,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u109 Z2364 109),Z7550,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z288,Z3319,Z288,Z288⟩,⟨(R Z1172 u24 24),(R (R Z4955 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6414,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2558 113),Z7712,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z3564,Z455,Z455⟩,⟨Z1384,(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),Z1384,Z1384⟩,⟨Z2082,Z6848,Z2082,Z2082⟩,(R Z2731 u125 125)⟩,⟨⟨Z741,Z3799,Z741,Z741⟩,⟨Z1500,Z5330,Z1500,Z1500⟩,⟨Z2239,(R (R Z7116 u24 24) u88 88),Z2239,Z2239⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z2985 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z823 80),Z3860,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1557 29),Z5434,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2270,(R (R Z7236 u24 24) u88 88),Z2270,Z2270⟩⟩,⟨⟨Z173,Z3092,Z173,Z173⟩,⟨Z1029,(R (R Z4907 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1822,(R (R Z5827 u39 39) u103 103),Z1822,Z1822⟩,⟨(R Z2457 u16 16),(R (R Z7637 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z324 u39 39),Z3382,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1299 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1954,Z6586,Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z7751,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3637,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,Z5066,Z1413,Z1413⟩,⟨Z2159,Z6952,Z2159,Z2159⟩,(R u126 Z2780 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3023,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R Z4737 u12 12) u76 76),Z923,Z923⟩,⟨Z1606,(R (R Z5551 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u45 Z2305 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3234 u64 64),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6046,Z1838,Z1838⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7655 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z353,Z3455,Z353,Z353⟩,⟨Z1337,(R (R Z4997 u12 12) u76 76),Z1337,Z1337⟩,⟨Z1975,Z6796,Z1975,Z1975⟩,⟨Z2654,Z7821,Z2654,Z2654⟩⟩,⟨⟨Z557,Z3715,Z557,Z557⟩,⟨Z1444,Z5158,Z1444,Z1444⟩,⟨Z2186,Z7017,Z2186,Z2186⟩,(R Z2838 u103 103)⟩⟩,⟨⟨⟨Z88,Z3046,Z88,Z88⟩,⟨Z968,Z4765,Z968,Z968⟩,⟨(R Z1736 u33 33),Z5679,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2333 45),(R (R Z7507 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,(R u128 Z3300 128),Z267,Z267⟩,⟨Z1138,(R (R Z4942 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1860,Z6242,Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3501,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1357,(R (R Z5015 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2056,(R (R Z6826 u24 24) u88 88),Z2056,Z2056⟩,Z2677⟩,⟨⟨(R Z693 u16 16),Z3762,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2223,Z7093,Z2223,Z2223⟩,(R u128 Z2874 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z4859,Z992,Z992⟩,⟨(R (R Z1788 u33 33) u39 39),Z5768,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u45 Z2385 45),(R (R Z7569 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,Z3324,Z292,Z292⟩,⟨Z1191,(R (R Z4959 u12 12) u76 76),Z1191,Z1191⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6454 u24 24) u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z7719,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z476,Z3587,Z476,Z476⟩,⟨Z1393,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2115 109),Z6853,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2750⟩,⟨⟨(R Z748 u16 16),Z3820,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5353,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2243,Z7143,Z2243,Z2243⟩,(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z2990 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 (R Z828 u76 76) 80),Z3875,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2279,Z7310,Z2279,Z2279⟩⟩,⟨⟨Z180,(R u128 Z3097 128),Z180,Z180⟩,⟨(R Z1036 u88 88),(R (R Z4911 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R (R Z5836 u39 39) u103 103),Z1826,Z1826⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7641 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z329,Z3395,Z329,Z329⟩,⟨Z1315,(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),Z1315,Z1315⟩,⟨Z1961,(R (R Z6719 u24 24) u88 88),Z1961,Z1961⟩,⟨Z2628,Z7773,Z2628,Z2628⟩⟩,⟨⟨Z524,Z3644,Z524,Z524⟩,⟨Z1420,(R (R Z5080 u39 39) u103 103),Z1420,Z1420⟩,⟨Z2171,(R (R Z6972 u24 24) u88 88),Z2171,Z2171⟩,Z2796⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3029,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R Z4741 u12 12) u76 76),Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5563 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),Z7490,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u128 Z3243 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u113 Z2511 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,Z3462,Z366,Z366⟩,⟨Z1344,(R (R Z5002 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2042,Z6807,Z2042,Z2042⟩,Z2663⟩,⟨⟨(R Z561 u76 76),Z3726,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1454,(R (R Z5169 u39 39) u103 103),Z1454,Z1454⟩,⟨Z2196,(R (R Z7056 u24 24) u88 88),Z2196,Z2196⟩,Z2843⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3050,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,Z4792,Z972,Z972⟩,⟨Z1751,(R (R Z5686 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u109 Z2356 109),Z7512,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z277,(R u128 (R u126 Z3304 126) 128),Z277,Z277⟩,⟨(R Z1143 u88 88),(R (R Z4946 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,Z6278,Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3512,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z5020 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2070,Z6832,Z2070,Z2070⟩,Z2681⟩,⟨⟨(R u80 Z709 80),Z3767,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1487 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2230,(R (R Z7108 u24 24) u88 88),Z2230,Z2230⟩,(R u128 Z2883 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3077 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R (R Z4868 u39 39) u103 103),Z999,Z999⟩,⟨Z1800,Z5783,Z1800,Z1800⟩,⟨(R u45 Z2398 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z296,Z3333,Z296,Z296⟩,⟨(R Z1196 u88 88),(R (R Z4963 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1935,(R (R Z6470 u24 24) u88 88),Z1935,Z1935⟩,⟨(R u49 Z2587 49),Z7730,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3596,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,(R (R Z5039 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z6859,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u80 Z758 80),Z3826,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2250,Z7150,Z2250,Z2250⟩,Z2962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2999,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,Z3883,Z900,Z900⟩,⟨(R u93 Z1582 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2293 u76 76),(R (R Z7333 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨(R Z189 u76 76),(R u45 (R u29 Z3124 29) 45),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1040 u88 88),(R (R Z4915 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,(R (R Z5982 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u80 Z2476 80),(R (R Z7646 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z340,Z3417,Z340,Z340⟩,⟨Z1324,(R (R Z4988 u12 12) u76 76),Z1324,Z1324⟩,⟨Z1966,Z6750,Z1966,Z1966⟩,⟨Z2646,Z7798,Z2646,Z2646⟩⟩,⟨⟨(R Z535 u12 12),Z3651,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1428,Z5108,Z1428,Z1428⟩,⟨Z2178,(R (R Z6976 u24 24) u88 88),Z2178,Z2178⟩,Z2820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3035,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),(R (R Z4745 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u80 Z1644 80),Z5589,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2321 109),Z7498,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,(R u128 (R u126 Z3292 126) 128),Z247,Z247⟩,⟨(R Z1116 u24 24),(R (R Z4933 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1852,(R (R Z6122 u24 24) u88 88),Z1852,Z1852⟩,⟨Z2522,(R (R Z7664 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3488,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1349,(R (R Z5006 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2047,(R (R Z6818 u24 24) u88 88),Z2047,Z2047⟩,Z2668⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,⟨(R Z1465 u76 76),(R (R Z5200 u39 39) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3055,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z982,Z4810,Z982,Z982⟩,⟨(R Z1759 u97 97),(R (R Z5729 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2360 109),Z7527,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z284,(R u128 Z3310 128),Z284,Z284⟩,⟨(R Z1147 u88 88),(R (R Z4951 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,Z6366,Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z7707,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3534,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R (R Z5025 u12 12) u76 76),Z1376,Z1376⟩,⟨(R Z2077 u103 103),Z6841,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u80 Z713 80),Z3793,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,(R (R Z7112 u24 24) u88 88),Z2235,Z2235⟩,(R u49 Z2907 49)⟩⟩,⟨⟨⟨Z148,(R u128 Z3083 128),Z148,Z148⟩,⟨Z1009,Z4875,Z1009,Z1009⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5795 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u109 Z2420 109),Z7581,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3341,Z300,Z300⟩,⟨Z1200,(R (R Z4968 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1941,(R (R Z6486 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u49 Z2591 49),Z7736,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z495,Z3616,Z495,Z495⟩,⟨Z1404,(R (R Z5044 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2144,(R (R Z6889 u24 24) u88 88),Z2144,Z2144⟩,Z2772⟩,⟨⟨(R u80 Z806 80),Z3847,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5383,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2259,(R (R Z7203 u24 24) u88 88),Z2259,Z2259⟩,(R Z2972 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2982,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z817 80),Z3855,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1554 29),Z5409,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2267 u12 12),(R (R Z7229 u24 24) u88 88),(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨(R Z165 u12 12),(R u128 Z3089 128),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1023,(R (R Z4904 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1819,(R (R Z5820 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2440,(R (R Z7634 u24 24) u88 88),Z2440,Z2440⟩⟩,⟨⟨Z317,Z3357,Z317,Z317⟩,⟨(R u93 Z1287 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z6570,Z1950,Z1950⟩,⟨(R u113 Z2612 113),Z7745,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3632,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5053 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2156,(R (R Z6947 u24 24) u88 88),Z2156,Z2156⟩,(R u126 Z2777 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3012,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z4734 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2302 45),(R (R Z7338 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z194,Z3211,Z194,Z194⟩,⟨(R u29 Z1051 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨(R u49 Z2492 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3451,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1333,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z1333,Z1333⟩,⟨Z1972,Z6793,Z1972,Z1972⟩,⟨Z2651,Z7806,Z2651,Z2651⟩⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,⟨Z1440,Z5150,Z1440,Z1440⟩,⟨Z2183,Z6994,Z2183,Z2183⟩,Z2835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3043,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u17 17),Z4756,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1733 u33 33),Z5667,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2329,(R (R Z7504 u24 24) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z263,(R u128 Z3297 128),Z263,Z263⟩,⟨Z1127,(R (R Z4939 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1857,(R (R Z6186 u24 24) u88 88),Z1857,Z1857⟩,⟨(R u49 Z2528 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3496,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1354,(R (R Z5012 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2052 u39 39),(R (R Z6823 u24 24) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2674⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5251,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2220,Z7086,Z2220,Z2220⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z988 u81 81),Z4831,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,(R (R Z5762 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7564,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z289,Z3320,Z289,Z289⟩,⟨Z1186,(R (R Z4956 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6418,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,Z7715,Z2574,Z2574⟩⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨Z1385,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1385,Z1385⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,Z2734⟩,⟨⟨Z742,Z3800,Z742,Z742⟩,⟨(R u29 Z1501 29),Z5333,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2240,Z7120,Z2240,Z2240⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2987,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R Z824 u76 76) 80),Z3861,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2271,Z7240,Z2271,Z2271⟩⟩,⟨⟨Z174,Z3093,Z174,Z174⟩,⟨Z1030,(R (R Z4908 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1823,(R (R Z5829 u39 39) u103 103),Z1823,Z1823⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7638 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z325 u39 39),Z3384,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1304 u81 81),(R (R Z4979 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1956,Z6602,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z7769,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z510,Z3639,Z510,Z510⟩,⟨Z1414,Z5072,Z1414,Z1414⟩,⟨Z2160,Z6957,Z2160,Z2160⟩,Z2783⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3024,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z4738 u12 12) u76 76),Z924,Z924⟩,⟨(R (R Z1627 u16 16) u24 24),Z5556,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2312 45),Z7370,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3235 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6047,Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z354,Z3456,Z354,Z354⟩,⟨Z1341,(R (R Z4998 u12 12) u76 76),Z1341,Z1341⟩,⟨Z1976,Z6799,Z1976,Z1976⟩,⟨Z2660,Z7830,Z2660,Z2660⟩⟩,⟨⟨Z558,Z3716,Z558,Z558⟩,⟨Z1448,Z5162,Z1448,Z1448⟩,⟨Z2187,Z7039,Z2187,Z2187⟩,(R Z2839 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3047,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,Z4783,Z969,Z969⟩,⟨(R Z1737 u33 33),(R (R Z5680 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2334 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z270,(R u128 (R u126 Z3301 126) 128),Z270,Z270⟩,⟨Z1139,(R (R Z4943 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1861,(R (R Z6246 u24 24) u88 88),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3503,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1358,(R (R Z5016 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2067,(R (R Z6827 u24 24) u88 88),Z2067,Z2067⟩,Z2678⟩,⟨⟨(R Z694 u16 16),Z3763,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5278,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,(R (R Z7095 u24 24) u88 88),Z2224,Z2224⟩,(R u128 Z2877 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3073 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R Z4860 u39 39) u103 103),Z993,Z993⟩,⟨(R Z1789 u33 33),Z5774,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 Z2386 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z293,Z3325,Z293,Z293⟩,⟨Z1192,(R (R Z4960 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1924,(R (R Z6458 u24 24) u88 88),Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z7720,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,⟨Z1394,(R (R Z5036 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6856,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2755 u62 62)⟩,⟨⟨(R u80 Z755 80),Z3821,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2245,Z7145,Z2245,Z2245⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2991 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R Z829 u76 76) 80),Z3880,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2282,Z7311,Z2282,Z2282⟩⟩,⟨⟨Z183,Z3098,Z183,Z183⟩,⟨(R Z1037 u88 88),(R (R Z4912 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,Z5863,Z1827,Z1827⟩,⟨(R u80 Z2470 80),(R (R Z7643 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z331,Z3397,Z331,Z331⟩,⟨Z1321,(R (R Z4984 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1962,Z6723,Z1962,Z1962⟩,⟨Z2633,Z7776,Z2633,Z2633⟩⟩,⟨⟨Z531,Z3645,Z531,Z531⟩,⟨Z1422,(R (R Z5094 u39 39) u103 103),Z1422,Z1422⟩,⟨Z2175,(R (R Z6973 u24 24) u88 88),Z2175,Z2175⟩,(R Z2810 u39 39)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,(R (R Z4742 u12 12) u76 76),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5565 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),Z7491,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 Z3245 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),(R (R Z4930 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1849,Z6106,Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3463,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1345,(R (R Z5003 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2044,Z6808,Z2044,Z2044⟩,Z2664⟩,⟨⟨(R Z562 u76 76),Z3729,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1460 u76 76),(R (R Z5171 u39 39) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2197,Z7059,Z2197,Z2197⟩,Z2846⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3051,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z4795,Z979,Z979⟩,⟨Z1753,Z5712,Z1753,Z1753⟩,⟨(R u109 Z2357 109),Z7515,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,(R u128 (R u126 Z3305 126) 128),Z281,Z281⟩,⟨(R Z1144 u88 88),(R (R Z4947 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1865,Z6286,Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3525,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),Z1369,Z1369⟩,⟨Z2071,Z6833,Z2071,Z2071⟩,(R u49 Z2682 49)⟩,⟨⟨(R u80 Z710 80),Z3773,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1489 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2232,(R (R Z7109 u24 24) u88 88),Z2232,Z2232⟩,(R Z2889 u88 88)⟩⟩,⟨⟨⟨Z139,(R u128 Z3079 128),Z139,Z139⟩,⟨Z1003,Z4869,Z1003,Z1003⟩,⟨Z1801,(R (R Z5789 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u109 Z2409 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z297,Z3335,Z297,Z297⟩,⟨(R Z1197 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,(R (R Z6474 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7733,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3613,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1401,(R (R Z5041 u12 12) u76 76),Z1401,Z1401⟩,⟨(R Z2133 u97 97),Z6860,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u80 Z759 80),Z3829,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5377,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2253,Z7156,Z2253,Z2253⟩,(R Z2967 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3003,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z901,Z3884,Z901,Z901⟩,⟨(R u93 Z1590 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2294 u76 76),(R (R Z7334 u24 24) u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩⟩,⟨⟨Z190,(R u128 (R u126 Z3195 126) 128),Z190,Z190⟩,⟨(R Z1041 u88 88),(R (R Z4917 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,(R (R Z5983 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u80 Z2479 80),(R (R Z7647 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z343,Z3418,Z343,Z343⟩,⟨Z1327,(R (R Z4990 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1967,Z6751,Z1967,Z1967⟩,⟨Z2647,Z7800,Z2647,Z2647⟩⟩,⟨⟨(R Z536 u12 12),Z3663,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1431,Z5120,Z1431,Z1431⟩,⟨Z2179,(R (R Z6978 u24 24) u88 88),Z2179,Z2179⟩,Z2822⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3037,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R (R Z4746 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5590 u39 39) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2322 109),Z7499,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z251,(R u128 (R u126 Z3293 126) 128),Z251,Z251⟩,⟨(R Z1117 u24 24),(R (R Z4934 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1853,Z6134,Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R (R Z7665 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z380,Z3489,Z380,Z380⟩,⟨Z1350,(R (R Z5007 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2048,(R (R Z6819 u24 24) u88 88),Z2048,Z2048⟩,Z2669⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3739,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5207,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2211,Z7082,Z2211,Z2211⟩,(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3056,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u81 81),(R (R Z4818 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1760 u97 97),(R (R Z5731 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7528,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z285,(R u128 Z3315 128),Z285,Z285⟩,⟨Z1148,(R (R Z4952 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1869,Z6374,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z7708,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3536,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5026 u12 12) u76 76),Z1380,Z1380⟩,⟨(R Z2078 u103 103),Z6842,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z715,Z3794,Z715,Z715⟩,⟨(R u93 Z1494 93),Z5302,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2236,(R (R Z7113 u24 24) u88 88),Z2236,Z2236⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨Z160,(R u128 Z3085 128),Z160,Z160⟩,⟨(R Z1011 u24 24),(R (R Z4876 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5799,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2421 109),Z7582,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z302,Z3351,Z302,Z302⟩,⟨Z1254,(R (R Z4969 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1943,Z6534,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z7738,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3617,Z502,Z502⟩,⟨Z1406,(R (R Z5046 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2145,Z6903,Z2145,Z2145⟩,Z2773⟩,⟨⟨(R u80 Z807 80),Z3848,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R (R Z5393 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2263,Z7204,Z2263,Z2263⟩,(R u126 Z2973 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2983 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z818 80),Z3856,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1555 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2268 u12 12),(R (R Z7230 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨(R Z166 u12 12),(R u128 Z3090 128),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1024,(R (R Z4905 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1820,(R (R Z5822 u39 39) u103 103),Z1820,Z1820⟩,⟨Z2446,(R (R Z7635 u24 24) u88 88),Z2446,Z2446⟩⟩,⟨⟨(R Z322 u39 39),Z3359,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6574,Z1951,Z1951⟩,⟨(R u113 Z2613 113),Z7748,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3633,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1411,(R (R Z5055 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2157,Z6948,Z2157,Z2157⟩,(R u126 Z2778 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3018,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R Z4735 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1595 93),Z5541,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2303 45),(R (R Z7339 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3232 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u17 17),(R (R Z4923 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1836,Z6034,Z1836,Z1836⟩,⟨(R u49 Z2496 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3452,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1335,(R (R Z4995 u12 12) u76 76),Z1335,Z1335⟩,⟨Z1973,(R (R Z6794 u24 24) u88 88),Z1973,Z1973⟩,⟨Z2652,Z7812,Z2652,Z2652⟩⟩,⟨⟨Z555,Z3691,Z555,Z555⟩,⟨Z1441,Z5153,Z1441,Z1441⟩,⟨Z2184,Z7009,Z2184,Z2184⟩,(R Z2836 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3044,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u17 17),Z4759,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1734 u33 33),Z5668,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2330 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z264,(R u128 Z3298 128),Z264,Z264⟩,⟨Z1128,(R (R Z4940 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1858,Z6194,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3498,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1355,(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),Z1355,Z1355⟩,⟨(R Z2053 u39 39),(R (R Z6824 u24 24) u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3760,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5252,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2221,Z7088,Z2221,Z2221⟩,(R u128 Z2871 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3067,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,Z4843,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5764 u39 39) u103 103),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2382,(R (R Z7567 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨Z290,Z3321,Z290,Z290⟩,⟨Z1187,(R (R Z4957 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z7716,Z2575,Z2575⟩⟩,⟨⟨Z465,Z3575,Z465,Z465⟩,⟨Z1390,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1390,Z1390⟩,⟨(R u45 Z2084 45),Z6850,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2737⟩,⟨⟨(R Z746 u16 16),Z3811,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5343,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z7121,Z2241,Z2241⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2988,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u80 (R Z825 u76 76) 80),Z3866,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2273,Z7307,Z2273,Z2273⟩⟩,⟨⟨Z177,(R u128 Z3095 128),Z177,Z177⟩,⟨Z1031,(R (R Z4909 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1824,(R (R Z5832 u39 39) u103 103),Z1824,Z1824⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7639 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z326 u39 39),Z3385,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1307,(R (R Z4980 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1957,Z6606,Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z7770,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3641,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1417,Z5073,Z1417,Z1417⟩,⟨Z2162,(R (R Z6959 u24 24) u88 88),Z2162,Z2162⟩,Z2787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3026,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4739 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5560 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2313 109),Z7377,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3237,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,(R (R Z6054 u24 24) u88 88),Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3458,Z357,Z357⟩,⟨Z1342,(R (R Z4999 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2030,Z6800,Z2030,Z2030⟩,⟨Z2661,Z7840,Z2661,Z2661⟩⟩,⟨⟨(R Z559 u76 76),Z3719,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,Z5164,Z1450,Z1450⟩,⟨Z2188,(R (R Z7041 u24 24) u88 88),Z2188,Z2188⟩,Z2840⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3048,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z970,Z4787,Z970,Z970⟩,⟨Z1749,(R (R Z5683 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u45 Z2336 45),(R (R Z7509 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z275,(R u128 (R u126 Z3302 126) 128),Z275,Z275⟩,⟨Z1140,(R (R (R (R Z4944 u12 12) u39 39) u76 76) u103 103),Z1140,Z1140⟩,⟨Z1862,Z6258,Z1862,Z1862⟩,⟨Z2548,(R (R Z7678 u24 24) u88 88),Z2548,Z2548⟩⟩,⟨⟨(R Z402 u88 88),Z3505,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,(R (R Z5017 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2068,Z6829,Z2068,Z2068⟩,Z2679⟩,⟨⟨(R Z695 u16 16),Z3764,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z5282,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z7099,Z2225,Z2225⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3074 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,Z4862,Z997,Z997⟩,⟨(R (R Z1791 u33 33) u39 39),Z5779,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u45 Z2394 45),(R (R Z7571 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z294,Z3326,Z294,Z294⟩,⟨Z1193,(R (R Z4961 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1925,(R (R Z6462 u24 24) u88 88),Z1925,Z1925⟩,⟨(R u49 Z2579 49),Z7721,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3591,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1395,(R (R Z5037 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6857,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2762 126)⟩,⟨⟨(R u80 Z756 80),Z3823,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),Z5358,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2247,Z7146,Z2247,Z2247⟩,Z2950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z3881,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5478,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2290 u76 76),(R (R Z7320 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨Z186,Z3102,Z186,Z186⟩,⟨(R Z1038 u88 88),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R (R Z5907 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7644 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z332,Z3399,Z332,Z332⟩,⟨Z1322,(R (R Z4985 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1963,(R (R Z6736 u24 24) u88 88),Z1963,Z1963⟩,⟨Z2639,Z7779,Z2639,Z2639⟩⟩,⟨⟨(R Z533 u12 12),Z3647,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1424,Z5099,Z1424,Z1424⟩,⟨Z2176,(R (R Z6974 u24 24) u88 88),Z2176,Z2176⟩,(R Z2813 u39 39)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3033,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u81 81),(R (R (R (R Z4743 u12 12) u39 39) u76 76) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5569,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),Z7494,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3263 u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z4931 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3464,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1347,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z1347,Z1347⟩,⟨Z2045,Z6811,Z2045,Z2045⟩,Z2666⟩,⟨⟨(R Z563 u76 76),Z3730,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1462 u76 76),Z5180,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2198,Z7060,Z2198,Z2198⟩,Z2852⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3052,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4804,Z980,Z980⟩,⟨Z1755,Z5713,Z1755,Z1755⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7516,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z282,(R u128 (R u126 Z3306 126) 128),Z282,Z282⟩,⟨(R Z1145 u88 88),(R (R Z4948 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,(R (R Z6354 u24 24) u88 88),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z7705,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5022 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2072,Z6839,Z2072,Z2072⟩,(R u113 Z2708 113)⟩,⟨⟨(R u80 Z711 80),Z3774,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1490 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2233,(R (R Z7110 u24 24) u88 88),Z2233,Z2233⟩,Z2893⟩⟩,⟨⟨⟨Z141,Z3080,Z141,Z141⟩,⟨Z1004,Z4872,Z1004,Z1004⟩,⟨Z1811,(R (R Z5792 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u109 Z2411 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z298,Z3337,Z298,Z298⟩,⟨(R Z1198 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,(R (R Z6478 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z7734,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3614,Z491,Z491⟩,⟨Z1402,(R (R Z5042 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2136,Z6861,Z2136,Z2136⟩,Z2770⟩,⟨⟨Z776,Z3830,Z776,Z776⟩,⟨(R u93 Z1531 93),Z5379,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2254,(R (R Z7176 u24 24) u88 88),Z2254,Z2254⟩,(R Z2969 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3005,Z35,Z35⟩,⟨Z902,Z3885,Z902,Z902⟩,⟨(R u93 Z1591 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2297 45),(R (R Z7335 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z191 u76 76),(R u128 (R u126 Z3198 126) 128),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1042,(R (R Z4918 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1832,Z5998,Z1832,Z1832⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7648 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z347,Z3422,Z347,Z347⟩,⟨Z1328,(R (R Z4991 u12 12) u76 76),Z1328,Z1328⟩,⟨Z1968,(R (R Z6752 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2648,Z7801,Z2648,Z2648⟩⟩,⟨⟨(R Z537 u12 12),Z3672,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1437 u12 12),(R (R Z5130 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2180,(R (R Z6980 u24 24) u88 88),Z2180,Z2180⟩,Z2828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4747 u12 12) u76 76),Z936,Z936⟩,⟨Z1712,(R (R Z5629 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u109 Z2324 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,(R u128 (R u126 Z3294 126) 128),Z256,Z256⟩,⟨(R Z1118 u24 24),(R (R Z4936 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,Z6142,Z1854,Z1854⟩,⟨(R u49 Z2524 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3491,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1351,(R (R Z5008 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2049,(R (R Z6820 u24 24) u88 88),Z2049,Z2049⟩,Z2670⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3741,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z5221,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,(R (R Z7083 u24 24) u88 88),Z2212,Z2212⟩,(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3060,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u81 81),Z4819,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1761 u97 97),(R (R Z5753 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2362 109),Z7529,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z286,Z3317,Z286,Z286⟩,⟨Z1167,(R (R Z4953 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1870,(R (R Z6402 u24 24) u88 88),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z7709,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3540,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5028 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2080 u103 103),Z6843,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z722,Z3795,Z722,Z722⟩,⟨(R u93 Z1496 93),Z5307,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,(R (R Z7114 u24 24) u88 88),Z2237,Z2237⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3086,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1017,(R (R Z4879 u39 39) u103 103),Z1017,Z1017⟩,⟨(R Z1815 u97 97),Z5804,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u109 Z2424 109),Z7605,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z303,Z3352,Z303,Z303⟩,⟨(R u29 Z1255 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z6538,Z1945,Z1945⟩,⟨(R u113 Z2603 113),Z7741,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z3618,Z503,Z503⟩,⟨Z1407,(R (R Z5047 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2150,Z6918,Z2150,Z2150⟩,(R u126 Z2774 126)⟩,⟨⟨(R u80 Z811 80),Z3850,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5394 u39 39) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2264 u12 12),Z7213,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z2984 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z819 80),Z3857,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1556 29),Z5424,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2269,(R (R Z7231 u24 24) u88 88),Z2269,Z2269⟩⟩,⟨⟨(R Z167 u12 12),(R u128 Z3091 128),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1025,(R (R Z4906 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1821,(R (R Z5824 u39 39) u103 103),Z1821,Z1821⟩,⟨(R Z2456 u64 64),(R (R Z7636 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z3375,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,Z6578,Z1953,Z1953⟩,⟨(R u113 Z2614 113),Z7749,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3635,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1412,(R (R Z5065 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2158,Z6949,Z2158,Z2158⟩,Z2779⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3022,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z4736 u12 12) u76 76),Z922,Z922⟩,⟨Z1604,(R (R Z5543 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u45 Z2304 45),(R (R Z7340 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3233 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6045,Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3454,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,(R (R Z4996 u12 12) u76 76),Z1336,Z1336⟩,⟨Z1974,Z6795,Z1974,Z1974⟩,⟨Z2653,Z7820,Z2653,Z2653⟩⟩,⟨⟨Z556,Z3708,Z556,Z556⟩,⟨Z1443,(R (R Z5157 u39 39) u103 103),Z1443,Z1443⟩,⟨Z2185,Z7010,Z2185,Z2185⟩,(R Z2837 u103 103)⟩⟩,⟨⟨⟨Z87,Z3045,Z87,Z87⟩,⟨Z967,Z4761,Z967,Z967⟩,⟨(R Z1735 u33 33),(R (R Z5672 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2331 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z265,(R u128 Z3299 128),Z265,Z265⟩,⟨Z1131,(R (R Z4941 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1859,Z6210,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3500,Z392,Z392⟩,⟨Z1356,(R (R Z5014 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2055 u39 39),(R (R Z6825 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2676⟩,⟨⟨Z671,Z3761,Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2222,Z7092,Z2222,Z2222⟩,Z2872⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3068,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,(R (R Z4851 u39 39) u103 103),Z991,Z991⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5767 u39 39) u103 103),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u45 Z2383 45),(R (R Z7568 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,Z3323,Z291,Z291⟩,⟨Z1190,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R Z6450 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2576 49),Z7718,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z469,Z3581,Z469,Z469⟩,⟨Z1392,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2110 109),Z6851,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2746⟩,⟨⟨(R Z747 u16 16),Z3818,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5345,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2242,Z7138,Z2242,Z2242⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2989 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 (R Z826 u76 76) 80),Z3868,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5453,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2276,(R (R Z7308 u24 24) u88 88),Z2276,Z2276⟩⟩,⟨⟨Z179,(R u128 Z3096 128),Z179,Z179⟩,⟨Z1035,(R (R Z4910 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1825,(R (R Z5834 u39 39) u103 103),Z1825,Z1825⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7640 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z328,Z3393,Z328,Z328⟩,⟨Z1310,(R (R Z4982 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1960,Z6630,Z1960,Z1960⟩,⟨Z2626,Z7772,Z2626,Z2626⟩⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,⟨Z1418,Z5079,Z1418,Z1418⟩,⟨Z2170,(R (R Z6971 u24 24) u88 88),Z2170,Z2170⟩,Z2789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3028,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z4740 u12 12) u76 76),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5562 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u128 Z3242 128),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6058,Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z360,Z3460,Z360,Z360⟩,⟨Z1343,(R (R Z5001 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2041,(R (R Z6806 u24 24) u88 88),Z2041,Z2041⟩,Z2662⟩,⟨⟨(R Z560 u76 76),Z3725,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1452,(R (R Z5168 u39 39) u103 103),Z1452,Z1452⟩,⟨Z2189,Z7054,Z2189,Z2189⟩,Z2841⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3049,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,(R (R Z4791 u39 39) u103 103),Z971,Z971⟩,⟨Z1750,(R (R Z5684 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u45 Z2338 45),(R (R Z7510 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z276,(R u128 (R u126 Z3303 126) 128),Z276,Z276⟩,⟨(R Z1142 u88 88),(R (R Z4945 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z6266,Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z406,Z3506,Z406,Z406⟩,⟨Z1360,(R (R Z5018 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2069,Z6831,Z2069,Z2069⟩,Z2680⟩,⟨⟨(R u80 Z708 80),Z3765,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,(R (R Z7107 u24 24) u88 88),Z2229,Z2229⟩,(R u128 Z2880 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3075 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,Z4864,Z998,Z998⟩,⟨Z1799,Z5780,Z1799,Z1799⟩,⟨(R u45 Z2395 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z295,Z3328,Z295,Z295⟩,⟨(R Z1195 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1931,(R (R Z6466 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u49 Z2586 49),Z7723,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3595,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1396,(R (R Z5038 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6858,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2763⟩,⟨⟨(R u80 Z757 80),Z3825,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),Z5373,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2248,Z7149,Z2248,Z2248⟩,Z2961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2996,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3882,Z894,Z894⟩,⟨(R u93 Z1581 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2291 u76 76),(R (R Z7332 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨(R Z188 u76 76),(R u45 (R u29 Z3121 29) 45),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1039,(R (R Z4914 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1829,(R (R Z5981 u24 24) u88 88),Z1829,Z1829⟩,⟨(R u80 Z2474 80),(R (R Z7645 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z334,Z3413,Z334,Z334⟩,⟨Z1323,(R (R Z4987 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1965,Z6740,Z1965,Z1965⟩,⟨Z2645,Z7797,Z2645,Z2645⟩⟩,⟨⟨(R Z534 u12 12),Z3649,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1426,(R (R Z5107 u39 39) u103 103),Z1426,Z1426⟩,⟨Z2177,(R (R Z6975 u24 24) u88 88),Z2177,Z2177⟩,Z2817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3034,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),(R (R Z4744 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5578,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2319 109),Z7495,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,(R u128 (R u126 Z3291 126) 128),Z244,Z244⟩,⟨Z1114,(R (R Z4932 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7663 u24 24) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3465,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1348,(R (R Z5005 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,Z2667⟩,⟨⟨Z564,Z3732,Z564,Z564⟩,⟨(R Z1464 u76 76),Z5198,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2199,Z7061,Z2199,Z2199⟩,(R Z2861 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3054,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z4806,Z981,Z981⟩,⟨Z1756,(R (R Z5717 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u109 Z2359 109),Z7524,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z283,(R u128 Z3307 128),Z283,Z283⟩,⟨Z1146,(R (R Z4949 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1867,Z6362,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z7706,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R (R Z5023 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2076,Z6840,Z2076,Z2076⟩,(R u113 Z2713 113)⟩,⟨⟨(R u80 Z712 80),Z3783,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1491 93),Z5295,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2234,(R (R Z7111 u24 24) u88 88),Z2234,Z2234⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z147,Z3082,Z147,Z147⟩,⟨Z1005,Z4873,Z1005,Z1005⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5793 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u109 Z2412 109),Z7578,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z299,Z3339,Z299,Z299⟩,⟨(R Z1199 u88 88),(R (R Z4967 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,(R (R Z6482 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z7735,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z3615,Z492,Z492⟩,⟨Z1403,(R (R Z5043 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2139,Z6863,Z2139,Z2139⟩,(R u126 Z2771 126)⟩,⟨⟨(R u80 Z805 80),Z3843,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1532 93),Z5381,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2256,Z7202,Z2256,Z2256⟩,Z2970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u17 17),Z3886,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1592 93),Z5491,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2298 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z192 u76 76),(R u128 (R u126 Z3199 126) 128),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1044 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7649 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z348 u103 103),Z3427,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,(R (R Z4992 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨Z2649,Z7804,Z2649,Z2649⟩⟩,⟨⟨Z550,Z3679,Z550,Z550⟩,⟨(R Z1438 u12 12),Z5137,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2181,Z6984,Z2181,Z2181⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3041,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4748 u12 12) u76 76),Z941,Z941⟩,⟨Z1723,(R (R Z5655 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u109 Z2326 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,(R u128 Z3295 128),Z261,Z261⟩,⟨(R Z1119 u24 24),(R (R Z4937 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1855,Z6178,Z1855,Z1855⟩,⟨(R u49 Z2525 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3493,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1352,(R (R Z5009 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2050,(R (R Z6821 u24 24) u88 88),Z2050,Z2050⟩,Z2672⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3756,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5234,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,Z7084,Z2217,Z2217⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3061,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u81 81),Z4829,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1762 u97 97),Z5754,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7548,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z287,Z3318,Z287,Z287⟩,⟨(R Z1170 u24 24),(R (R Z4954 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z7710,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3542,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1382,Z1382⟩,⟨(R Z2081 u103 103),Z6845,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u113 Z2726 113)⟩,⟨⟨Z724,Z3797,Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),Z5326,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2238,(R (R Z7115 u24 24) u88 88),Z2238,Z2238⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3087,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1018,(R (R Z4880 u39 39) u103 103),Z1018,Z1018⟩,⟨(R (R Z1817 u97 97) u103 103),Z5811,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2433 u103 103),Z7609,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z305,Z3353,Z305,Z305⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z6542,Z1947,Z1947⟩,⟨(R u113 Z2604 113),Z7742,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3619,Z504,Z504⟩,⟨Z1408,(R (R Z5048 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2151,(R (R Z6920 u24 24) u88 88),Z2151,Z2151⟩,(R u126 Z2775 126)⟩,⟨⟨(R u80 Z812 80),Z3852,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5396 u39 39) u103 103),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2265 u12 12),(R (R Z7215 u24 24) u88 88),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u126 Z2978 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41321 ok41321)
