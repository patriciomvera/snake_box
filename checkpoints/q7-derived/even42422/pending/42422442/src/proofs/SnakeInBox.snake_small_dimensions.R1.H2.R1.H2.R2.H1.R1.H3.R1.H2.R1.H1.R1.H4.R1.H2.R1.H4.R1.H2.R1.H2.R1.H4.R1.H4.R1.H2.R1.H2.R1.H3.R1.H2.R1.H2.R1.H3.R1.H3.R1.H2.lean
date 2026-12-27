import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 1153049059096592422) (lf 57349)) (node (lf 12953444525) (lf 7379562399781945344016) (lf 12953444525) (lf 12953444525)) (node (lf 16577650899) (lf 9371765743541136310324) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 138002668585016) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3020005387) (lf 1008898681950724136) (lf 9076870070726705397868) (lf 3020005387)) (node (lf 135252682399910) (lf 9371756724247253647390) (lf 135252682399910) (lf 135252682399910)) (node (lf 193520556818512) (lf 9298059838636526469184) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756220) (lf 140754334695542) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269907) (lf 1116998268757762112) (lf 1269907) (lf 1269907)) (node (lf 21475369020) (lf 9371765736944066543656) (lf 21475369020) (lf 21475369020)) (node (lf 6912794663) (lf 136353804124246) (lf 6912794663) (lf 6912794663)) (node (lf 3162391) (lf 1062977062656868360) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 9298023798844391161900) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 140747891376140) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 936838887815544852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1099005860212703288) (lf 1335435)) (node (lf 1466419) (lf 7822338300747308433424) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 117659824472116) (lf 1745097) (lf 1745097)) (node (lf 140204444672243) (lf 1130531062973005892) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 7822338308443889827870) (lf 417835) (lf 417835)) (node (lf 876611) (lf 9371900858127027437632) (lf 876611) (lf 876611)) (node (lf 9445881521099197104318) (lf 1098956382188716040) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843345) (lf 13691543628) (lf 1843345) (lf 1843345)) (node (lf 97926681079912863791333380) (lf 9150503887250951602216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 9298167937122211463254) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522847) (lf 8559928838321111941132) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402149) (lf 9297870661063897497616) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 138550008840236) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 138001997414420) (lf 17248936169) (lf 17248936169)) (node (lf 3424597) (lf 936856480001851414) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 1153035866970128452) (lf 13221601413)) (node (lf 64324987412501) (lf 9372080975723843518480) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827027) (lf 9150449851752004452406) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363702) (lf 1130538759688732742) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 783713206178758790) (lf 954862082686738484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 9372080983420424912926) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 136352864600136) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 140748494503944) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274414891845003001860) (lf 14362894422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9372062974519473537064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 137999849668616) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 936825693676175372) (lf 3326251) (lf 3326251))) (node (node (lf 59926403964965) (lf 94567664025616) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791027728) (lf 8264952088618760306734) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 138004547862550) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 1044925280483213348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 864780749256523806) (lf 1153052359779008582) (lf 40134926016521)) (node (lf 31339772796967) (lf 9297933719155262193694) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 138550679928886) (lf 1826911) (lf 1826911)) (node (lf 16712130805) (lf 1130537662458789992) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 963870381587324982) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 139651667968076) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1044942872669356040) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1008922875703066708) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 9150395803058917769260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 17180876808) (lf 16980484331) (lf 16980484331)) (node (lf 3309881) (lf 738668407972724750) (lf 3309881) (lf 3309881))) (node (node (lf 61026049777679) (lf 7084360451406527102992) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 8265060175009817395246) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 137999849816102) (lf 68727329300533) (lf 68727329300533)) (node (lf 3342701) (lf 8707908128071660404772) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 1044942872669356088) (lf 548883)) (node (lf 12953444497) (lf 8265006115321614434320) (lf 12953444497) (lf 12953444497)) (node (lf 15101255893) (lf 8265006135112823734324) (lf 15101255893) (lf 15101255893)) (node (lf 9298262528114529304756) (lf 138004547862584) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 42334217707533) (lf 864785697394393132) (lf 1153056760912593012) (lf 42334217707533)) (node (lf 66524279136309) (lf 105563719991326) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305041) (lf 8265060184905422045248) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345000124) (lf 76969572139016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 156134677839884) (lf 1144019866924638272) (lf 156134677839884) (lf 156134677839884)) (node (lf 2105537) (lf 7527172394363048755240) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 138553498501216) (lf 15638257831) (lf 15638257831)) (node (lf 3326231) (lf 1071986461069115400) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241189) (lf 1144050653250650179) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538450182190) (lf 1130511268139532302) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3211591) (lf 936857579513495572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 774708755769425936) (lf 140753461166136) (lf 1089541)) (node (lf 3691405331) (lf 116557896908816) (lf 3691405331) (lf 3691405331)) (node (lf 2040009) (lf 8265096207105371308084) (lf 2040009) (lf 2040009)) (node (lf 140204444672183) (lf 1098986071620747332) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25840603766799) (lf 819750793317302307) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548459) (lf 9371864810638310735902) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 9150593972437638709312) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 127550328307720) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1335331) (lf 963882476215304259) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 117659019165736) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016103) (lf 9372081019704308629600) (lf 16712016103) (lf 16712016103)) (node (lf 3260709) (lf 738667307118788620) (lf 3260709) (lf 3260709))) (node (node (lf 1400875) (lf 7379454313390888255504) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 9298113870836938735660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958097) (lf 129752774836244) (lf 1958097) (lf 1958097)) (node (lf 3539287) (lf 1098992666072973334) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006706695) (lf 954852740864573456) (lf 9076861041537218084932) (lf 1006706695)) (node (lf 64324987297813) (lf 8264898036627138740254) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 7896107283534492270646) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1044949473161969744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44531361898505) (lf 1008913530995081268) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575917) (lf 7379472340983537303592) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 9371900862525073948744) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1044926379994693640) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 7822203208151649861676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 138001863180296) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 1153030365653811212) (lf 3506477) (lf 3506477))) (node (node (lf 11068532865973856059428) (lf 9297933711458680799248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399313) (lf 9150404811357684154414) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 17181925398) (lf 16443662515) (lf 16443662515)) (node (lf 3260771) (lf 140748494667812) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740205152082650513412) (lf 13087522846) (lf 9003056057440805912656) (lf 9740205152082650513412)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 9298113876334496874550) (lf 8523604055) (lf 8523604055)) (node (lf 16712114409) (lf 1130534364192292972) (lf 16712114409) (lf 16712114409))) (node (node (lf 3556941843) (lf 1135007172595253302) (lf 3556941843) (lf 3556941843)) (node (lf 12953575583) (lf 98967321215016) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 8265105227498765598796) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 140750642249736) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 1135023665269669972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 7379517379178834346028) (lf 13490512069) (lf 13490512069)) (node (lf 130307900154029) (lf 85221546852364) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506491) (lf 8560036925811680657422) (lf 3506491) (lf 3506491))) (node (node (lf 1360147563759845390) (lf 7822230214356251344912) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14295916741) (lf 136351119769646) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028083) (lf 1044926383417786406) (lf 139104933028083) (lf 139104933028083)) (node (lf 3482023) (lf 1044926379994841126) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1044943972181000248) (lf 1204357)) (node (lf 1417385) (lf 7527172381168909221904) (lf 1417385) (lf 1417385)) (node (lf 1843415) (lf 109963242962996) (lf 1843415) (lf 1843415)) (node (lf 69827109511255) (lf 138005219033144) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112709673787531) (lf 11544059948) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953542185) (lf 9298023791147809767454) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843409) (lf 117660629778496) (lf 1843409) (lf 1843409)) (node (lf 14093884496544902529118) (lf 140746883694600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 157236471259150) (lf 13423370312) (lf 157236471259150) (lf 157236471259150)) (node (lf 680003) (lf 8265042157312772997160) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 139654889193596) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 140753461166088) (lf 3473693) (lf 3473693))) (node (node (lf 31338833158153) (lf 6346391609265000529936) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 8265060173910305767468) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1062934733740933134) (lf 16040911023) (lf 16040911023)) (node (lf 3457353) (lf 140751447654420) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 16308936883) (lf 138548129792016) (lf 16308936883) (lf 16308936883)) (node (lf 1007711) (lf 9298167918430513791028) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 140750642700356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9961448974183116652550) (lf 954858789453594670) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564843) (lf 136350046027806) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 9372062987713613070400) (lf 1925351) (lf 1925351)) (node (lf 17249067233) (lf 114354578178056) (lf 17249067233) (lf 17249067233))) (node (node (lf 417827) (lf 1117004870861127756) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 139649252048936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016101) (lf 137998104625160) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 140746883760140) (lf 3211559) (lf 3211559))) (node (node (lf 90068884478223274941366282) (lf 9297915697060171284496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9150593961442522431532) (lf 1712209) (lf 1712209)) (node (lf 17248919761) (lf 138005219033108) (lf 17248919761) (lf 17248919761)) (node (lf 3490139) (lf 140753863868438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543626759) (lf 1116999919636250640) (lf 9002947965552190685254) (lf 1543626759)) (node (lf 134702859460773) (lf 6715389548831227346974) (lf 134702859460773) (lf 134702859460773)) (node (lf 1663131) (lf 7822338321638029361206) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 1130534362313244752) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1225023080250851336) (lf 1144013269854871604) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499765) (lf 9150359772062875484200) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 9371954905720602493000) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 108856349229064) (lf 3285391) (lf 3285391))) (node (node (lf 8412490009117514285188) (lf 16912769148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 9371729710346070769708) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 127553751547912) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1153035863212032012) (lf 3506479) (lf 3506479))) (node (node (lf 11611234469) (lf 7527055287578597376016) (lf 11611234469) (lf 11611234469)) (node (lf 14430150867) (lf 8265006131814288850990) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1044925283906158628) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 7674737337554715590692) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885787659) (lf 878296496611885096) (lf 1153051260938453072) (lf 2885787659)) (node (lf 11437512781245968695318) (lf 9150368773764572102686) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17114603743) (lf 9371954895824997842998) (lf 17114603743) (lf 17114603743)) (node (lf 1040507) (lf 140753327317100) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 12885426211) (lf 5704687637) (lf 5704687637)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 9371954907919625748556) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 1107994367903711240) (lf 3375377) (lf 3375377))) (node (node (lf 127004935774343) (lf 1117010363385823299) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027399365) (lf 8264961094718503436332) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 1130512367516958732) (lf 16980484301) (lf 16980484301)) (node (lf 3408193) (lf 1044913185855307790) (lf 3408193) (lf 3408193))) (node (node (lf 11745419407) (lf 7084369458605781860368) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 9150593962542034059310) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 1130534359494672422) (lf 139104933028069) (lf 139104933028069)) (node (lf 3162487) (lf 140748628885542) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1098992666072973368) (lf 1204359)) (node (lf 1581225) (lf 9150485859658302554128) (lf 1581225) (lf 1581225)) (node (lf 15101239497) (lf 9371846808334429126708) (lf 15101239497) (lf 15101239497)) (node (lf 69826975162455) (lf 1130512371275055172) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 774698310208405636) (lf 963864884029186092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511308765289750364200) (lf 7822320294045380313118) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942181) (lf 139650862661696) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 882783596853706760) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1581215) (lf 1135017065582231619) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 112161460944936) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 9298167936022699835476) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 6051171644292049518604) (lf 3408159) (lf 3408159))) (node (node (lf 10920724715757726105608) (lf 7526983229984559317008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510062301381) (lf 116559775957036) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 137999715434516) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3457357) (lf 91263223513110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 1482805) (lf 9371900831738748370960) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 105565330604086) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1062958374113345606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 711647915559436422) (lf 819754099167117364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 9298077857433082495048) (lf 1990891) (lf 1990891)) (node (lf 141304224751841) (lf 90163711868936) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 16844505096) (lf 16712016073) (lf 16712016073)) (node (lf 3326247) (lf 9002749775282748817420) (lf 3326247) (lf 3326247))) (node (node (lf 15772016811) (lf 6715389541134645952528) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 9372062976718496792620) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105577) (lf 138001863180310) (lf 2105577) (lf 2105577)) (node (lf 3408225) (lf 8707610890496253411364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 1144003925214478352) (lf 9076843028238220197958) (lf 4765048839)) (node (lf 134152566751396) (lf 7822194193255813709854) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 116560447045686) (lf 14832804045) (lf 14832804045)) (node (lf 1693419988264484920) (lf 140754334384208) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1187983) (lf 12214362166) (lf 1187983) (lf 1187983)) (node (lf 1024061) (lf 7379481348182792060968) (lf 1024061) (lf 1024061)) (node (lf 6778560549) (lf 117661435084876) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 135247849521160) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 17046683715) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590604) (lf 138004682096648) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424567) (lf 747675606019391502) (lf 3424567) (lf 3424567))) (node (node (lf 8707709974640019669132) (lf 9150368766067990708240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 8265042160611307880494) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867109) (lf 140748495478820) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342697) (lf 8781587017975575740452) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624270987) (lf 11275624488) (lf 9076861061328427384936) (lf 13624270987)) (node (lf 104465887019174) (lf 98966650126366) (lf 104465887019174) (lf 104465887019174)) (node (lf 1843297) (lf 109964048269376) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 140754334629998) (lf 2056427) (lf 2056427))) (node (node (lf 10256632915856606773254) (lf 954868679756505152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 7896026211044618059816) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 136353669906516) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 1071971067906097160) (lf 3178773) (lf 3178773))) (node (node (lf 6715398561535624495238) (lf 1144031961552699459) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 7379562415175108132908) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1130531059214909452) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522881) (lf 9002947934765865107470) (lf 3522881) (lf 3522881))) (node (node (lf 131403384971407) (lf 7822239221555506102288) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672326) (lf 7379517383576880857140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641074869) (lf 107762541953080) (lf 136905641074869) (lf 136905641074869)) (node (lf 3342711) (lf 8707800042780114944038) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 9076861025044543668262) (lf 155653)) (node (lf 1433773) (lf 7527136352371890192400) (lf 1433773) (lf 1433773)) (node (lf 14967038151) (lf 7379562419573154644020) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040563618513076) (lf 127553751547960) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140957189) (lf 1008913530189774888) (lf 9076897092324469669996) (lf 1140957189)) (node (lf 1107989974220161190) (lf 7527091324072197799966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 23623114832) (lf 9371846814931498893376) (lf 23623114832) (lf 23623114832)) (node (lf 1711436586065690684) (lf 639588113840177160) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269899) (lf 1135012667535654947) (lf 1269899) (lf 1269899)) (node (lf 21475369016) (lf 7379562412976084877352) (lf 21475369016) (lf 21475369016)) (node (lf 16040927463) (lf 138552827412566) (lf 16040927463) (lf 16040927463)) (node (lf 3211543) (lf 1099005860212703240) (lf 3211543) (lf 3211543))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 140754333827084) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293509) (lf 91263223513108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 116559171977283) (lf 140753058463800) (lf 1597579)) (node (lf 3691421747) (lf 8265060158517142978576) (lf 3691421747) (lf 3691421747)) (node (lf 2040021) (lf 123157382692916) (lf 2040021) (lf 2040021)) (node (lf 136905775538359) (lf 1062957274601717828) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 918828891648401540) (lf 1144008874291871788) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1414197357230571562) (lf 7896125284738862252062) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 942147) (lf 8265105220901695832128) (lf 942147) (lf 942147)) (node (lf 9408965512754617893054) (lf 140747017928712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843393) (lf 13690830915) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 9298077839840896450600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 9371954913417183887446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178789) (lf 9002650696090946486284) (lf 3178789) (lf 3178789))) (node (node (lf 15637749927) (lf 9371657637358869921808) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 139649520484396) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958121) (lf 138002668584980) (lf 1958121) (lf 1958121)) (node (lf 3539285) (lf 1044942872669356054) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 31339638464533) (lf 7379454321087469649950) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 9298023804341949300790) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968232630) (lf 140750777180230) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1187857) (lf 963869287243235380) (lf 1187857) (lf 1187857)) (node (lf 9224227824150015983770) (lf 6641602578033813061672) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 138551887888456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482770506747171569856) (lf 91263223513096) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517413531813) (lf 15033172003) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 9372080988917983051816) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 10402332680) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 140746884055052) (lf 3375405) (lf 3375405))) (node (node (lf 59926403964941) (lf 7822194185559232315408) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432137) (lf 100067235512366) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 138004682096662) (lf 7986913395) (lf 7986913395)) (node (lf 3539297) (lf 1062939679261130788) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061023700435124228) (lf 918841536971112478) (lf 1153056757825585222) (lf 9740061023700435124228)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 139650191573046) (lf 6510338135) (lf 6510338135)) (node (lf 17249018103) (lf 1130538761970434152) (lf 17249018103) (lf 17249018103))) (node (node (lf 1543675923) (lf 1008906378532012067) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 6715425583125804515368) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 8265096220299510841420) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 1062957271447273480) (lf 3260681) (lf 3260681))) (node (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 17181925384) (lf 15906726093) (lf 15906726093)) (node (lf 3359035) (lf 8560027918612425900046) (lf 3359035) (lf 3359035))) (node (node (lf 1360112928808026126) (lf 7379508356586416799760) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1531287650685304900) (lf 116559910174766) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727329169461) (lf 1130511269750145062) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162479) (lf 9076861023945032040484) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1098986069003108408) (lf 77978150488493595035746308)) (node (lf 1581231) (lf 9150449830861283524624) (lf 1581231) (lf 1581231)) (node (lf 14430150857) (lf 9150449850652492824628) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 138004682096696) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3020005381) (lf 900814488306475052) (lf 3020005381) (lf 3020005381)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 9150503900445091135552) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 882782497342062600) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 109962437656616) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 139653010145376) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1099008059235991560) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 1144052854756982908) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 8265042159511796252716) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 936833944174329870) (lf 17114718443) (lf 17114718443)) (node (lf 3227975) (lf 1044943972181000212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 774698305241579536) (lf 140753863868472) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 117657408552976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867253227720) (lf 8265105214304626065460) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905775440087) (lf 1130537660042870852) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 25840603750411) (lf 864786796906020910) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 9298167925027583557696) (lf 1990885) (lf 1990885)) (node (lf 141304359002305) (lf 91262015422472) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 303139) (lf 963882483530252364) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 123156577386536) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 9372081032898448162936) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 76969572204556) (lf 3309861) (lf 3309861))) (node (node (lf 3154485291) (lf 7527028265980833103888) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 8265105209906579554348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919785) (lf 138004547862548) (lf 17248919785) (lf 17248919785)) (node (lf 3359067) (lf 140751447654422) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 954842291477438480) (lf 1153055658179723332) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 9371702681051725103134) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056403) (lf 8265042165009354391606) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 1130531063778312272) (lf 2039929) (lf 2039929))) (node (node (lf 44531361882121) (lf 1116991674574110772) (lf 44531361882121) (lf 44531361882121)) (node (lf 532541) (lf 94569274638376) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 8265105225299742343240) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1062940778772611080) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436549) (lf 16644333688) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 138001997414408) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 8560226075896518934540) (lf 3359023) (lf 3359023))) (node (node (lf 11068532857727317475340) (lf 9371720687753653223440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206673) (lf 9297978763947629002798) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 1130494776941264932) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 7305793448880598712356) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205152083120300038) (lf 954852741804097566) (lf 9076843033735778336848) (lf 9740205152083120300038)) (node (lf 65424633258007) (lf 7822203200455068467230) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 8265105215404137693238) (lf 6376054815) (lf 6376054815)) (node (lf 17249018089) (lf 1130537662727225452) (lf 17249018089) (lf 17249018089))) (node (node (lf 5704425491) (lf 1144014371850010678) (lf 5704425491) (lf 5704425491)) (node (lf 17114341567) (lf 7822230227550390878248) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 9371909871923351961676) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 936857579513495560) (lf 3162383) (lf 3162383))) (node (node (lf 100617059377319) (lf 1144030862041055299) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 7527091331768779194412) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 137998104985612) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 9076545759876487626766) (lf 3522875) (lf 3522875))) (node (node (lf 11745452199) (lf 9150395787665754980368) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 138550143057966) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320629) (lf 1130531060959739942) (lf 136905641320629) (lf 136905641320629)) (node (lf 3178869) (lf 1062940778772758566) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1107994367903711288) (lf 1335429)) (node (lf 1581229) (lf 109960827043856) (lf 1581229) (lf 1581229)) (node (lf 16711868617) (lf 8265042163909842763828) (lf 16711868617) (lf 16711868617)) (node (lf 69827109511223) (lf 17181139000) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552835723) (lf 11543273516) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524816023605) (lf 9371810767442782191646) (lf 66524816023605) (lf 66524816023605)) (node (lf 2105569) (lf 123158187999296) (lf 2105569) (lf 2105569)) (node (lf 1720444884832141422) (lf 738668406630367240) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14966579343) (lf 954873077803057219) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 9150485872852442087464) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8265105231896812109908) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 140753863868424) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999397) (lf 6420178585559972954128) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 9150503889449974857772) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1130533258372415502) (lf 17114718383) (lf 17114718383)) (node (lf 3244363) (lf 1108015258624950292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 810737552788455440) (lf 9002902928456405270596) (lf 1409392645)) (node (lf 12282388627) (lf 139647641436176) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 9371954894725486215220) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 140754334285892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96217938911371) (lf 1008901980485435427) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 138549069316126) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 9372081002112122585152) (lf 1990887) (lf 1990887)) (node (lf 17249067201) (lf 127550328324104) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 8265096200508301541416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 85221680726024) (lf 15638241481) (lf 15638241481)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943))) (node (node (lf 11745468587) (lf 9371702673355143708688) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 9298167914032467279916) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 17181925396) (lf 2105581) (lf 2105581)) (node (lf 3539291) (lf 747687701855387684) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764852231) (lf 1134996725959720976) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 103366241173668) (lf 7084324430306089467934) (lf 103366241173668) (lf 103366241173668)) (node (lf 9224371956932425629850) (lf 8265060179407863906358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306077753) (lf 1130537660848177232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1225023080250834952) (lf 864791188308672547) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389107765) (lf 9297933724652820332584) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 9298276015816687157320) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 114354578456584) (lf 3293443) (lf 3293443))) (node (node (lf 8412526037914533249156) (lf 16912449603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 138004279394312) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 9076861010750892507148) (lf 3277107) (lf 3277107))) (node (node (lf 11611185293) (lf 95667175669776) (lf 11611185293) (lf 11611185293)) (node (lf 16309199059) (lf 7527172397661583638574) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867123) (lf 1130531060825522212) (lf 68727597867123) (lf 68727597867123)) (node (lf 3228009) (lf 8560181053094384680996) (lf 3228009) (lf 3228009)))) (node (node (node (lf 5033287691) (lf 900827139132686376) (lf 1153052360450097232) (lf 5033287691)) (node (lf 11437512780695877238806) (lf 9297942726354516951070) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 140754334613612) (lf 2072827) (lf 2072827))) (node (node (lf 10182981059645083369476) (lf 12886237248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819226783) (lf 7527091329569755938856) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 9372062994310682837068) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 140750776483848) (lf 3408145) (lf 3408145))) (node (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012101) (lf 9150404810258172526636) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 936833944040112140) (lf 16980484269) (lf 16980484269)) (node (lf 3440961) (lf 1062927584633225230) (lf 3440961) (lf 3440961))) (node (node (lf 16040452263) (lf 7379517363785671557136) (lf 16040452263) (lf 16040452263)) (node (lf 65426781003799) (lf 9298167915131978907694) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 1130537658029604902) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211639) (lf 1153029267886997542) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1107999865461932088) (lf 1335431)) (node (lf 1384593) (lf 9298059812248247402512) (lf 1384593) (lf 1384593)) (node (lf 16711950549) (lf 8265060178308352278580) (lf 16711950549) (lf 16711950549)) (node (lf 69826975031351) (lf 936856485035114564) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918813498284261508) (lf 1008900885470511148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511308769138242404392) (lf 7896107270340352737310) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 827459) (lf 8265096213702441074752) (lf 827459) (lf 827459)) (node (lf 9445881521099734106334) (lf 936826793187459080) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843359) (lf 1135017070347386952) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 9371954912317672259668) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440927) (lf 6124958620587021942796) (lf 3440927) (lf 3440927))) (node (node (lf 10920940896786378440740) (lf 86871082516496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130306155323589) (lf 117659287601196) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936173) (lf 137999849668628) (lf 17248936173) (lf 17248936173)) (node (lf 3178833) (lf 891803990382395414) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 900799095143686160) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 7822284278442500816950) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1130533262130511942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 783705509597364358) (lf 864790088998453300) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056371) (lf 9150593953745941037086) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 116561655005256) (lf 1925315) (lf 1925315)) (node (lf 141304224751809) (lf 936838887815544840) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 9150593959243499175976) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016041) (lf 90170355646472) (lf 16712016041) (lf 16712016041)) (node (lf 3457321) (lf 1153011673955860492) (lf 3457321) (lf 3457321))) (node (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791060552) (lf 9372080991117006307372) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1908945) (lf 138001997414422) (lf 1908945) (lf 1908945)) (node (lf 3440993) (lf 1153012775078117412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 1143993478645571600) (lf 1153049061244076102) (lf 11208351879)) (node (lf 1098981675319574692) (lf 7895981169550786134046) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353237) (lf 117659958689846) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988130267192) (lf 1062977065811017832) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1187981) (lf 954863187500105782) (lf 1187981) (lf 1187981)) (node (lf 12953559221) (lf 95668786282536) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 123158993305676) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 17180327944) (lf 3514795) (lf 3514795))) (node (node (lf 56628003282983) (lf 17047249022) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259986953) (lf 98967589650476) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 138005084798984) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3178809) (lf 78069083848718) (lf 3178809) (lf 3178809))) (node (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 9298059828740921819182) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867093) (lf 140748495216676) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 9002947946860493013028) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 1153052362060709992) (lf 7453250302387237781643)) (node (lf 1107989974220161190) (lf 8264952079822667284510) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818512) (lf 7822320312737077985344) (lf 193520556818512) (lf 193520556818512)) (node (lf 2072701) (lf 1130538762775740532) (lf 2072701) (lf 2072701))) (node (node (lf 10256777031044682629126) (lf 963875879145439267) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223011896) (lf 8264961092519480180776) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927719) (lf 138552693194836) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 1098992666072973320) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707362447522) (lf 1144031966183538774) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328511995280900106) (lf 105564659515436) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307497500845) (lf 1062934733606715404) (lf 130307497500845) (lf 130307497500845)) (node (lf 3547567) (lf 1153035863346249742) (lf 3547567) (lf 3547567))) (node (node (lf 131403384938639) (lf 9150404794865009737744) (lf 131403384938639) (lf 131403384938639)) (node (lf 12617996332616565440534) (lf 8264961099116549947444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 138001863180344) (lf 139104664461525) (lf 139104664461525)) (node (lf 3408249) (lf 9002947947960004640806) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 891820483057057848) (lf 548869)) (node (lf 12953444521) (lf 105562780467216) (lf 12953444521) (lf 12953444521)) (node (lf 16577650887) (lf 105565196386356) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618382004) (lf 138004279394360) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3020038157) (lf 1135014319756378152) (lf 1153055660864077932) (lf 3020038157)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 112163071557696) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 76967156219912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 19059408916) (lf 1135014321366990912) (lf 19059408916) (lf 19059408916)) (node (lf 1581247) (lf 105564391079976) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 139652339056726) (lf 16577798375) (lf 16577798375)) (node (lf 3277079) (lf 1108013059601661960) (lf 3277079) (lf 3277079))) (node (node (lf 31338833174565) (lf 1135043456478969976) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 747675611723776014) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342661) (lf 114354578456596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 878288798419763216) (lf 1108015258624950328) (lf 1597587)) (node (lf 3557187603) (lf 9150503874056812068880) (lf 3557187603) (lf 3557187603)) (node (lf 1843401) (lf 136351522422836) (lf 1843401) (lf 1843401)) (node (lf 140204444672231) (lf 1130533261996294212) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171471) (lf 1144008871808360492) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 9150548936441364922432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002361) (lf 108856348934152) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15101075601) (lf 13691805772) (lf 15101075601) (lf 15101075601)) (node (lf 97926681115943859833552900) (lf 9371864816135868874792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757367775272) (lf 9298276029010826690656) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3195173) (lf 9076437672385918910476) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 6715371526736136437776) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 8265096202707324796972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 127553751547924) (lf 17248936145) (lf 17248936145)) (node (lf 3359063) (lf 936857579513495574) (lf 3359063) (lf 3359063)))) (node (node (node (lf 107763146522757) (lf 13087408144) (lf 9076843027138708570180) (lf 107763146522757)) (node (lf 64325255864357) (lf 7527028273677414498334) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 9371810780636921724982) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 140750776918086) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 963869282075697204) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 6715389554328785485864) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 139651399532616) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 891803990382395400) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 15033720928) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789314) (lf 6715398563727063498796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726091) (lf 16844783624) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 7674728317161321299980) (lf 3391789) (lf 3391789))) (node (node (lf 59926403915789) (lf 8264916043329066860560) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 7822239238048180518958) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 138005084798998) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 1098968476816965668) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205138888510980100) (lf 10940039198) (lf 8707908152260916215888) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 7379481342685233922078) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523620447) (lf 8265096208204882935862) (lf 8523620447) (lf 8523620447)) (node (lf 16712130793) (lf 140754334580840) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 1135012671898681516) (lf 7379508369780556333096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676901) (lf 9150539935839179931724) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1098986069003108360) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1117009266760155220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101424440460528091144) (lf 9371756731943835041836) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726061) (lf 698136016963354636) (lf 15906726061) (lf 15906726061)) (node (lf 3391803) (lf 747675607227482126) (lf 3391803) (lf 3391803))) (node (node (lf 1360147563759878182) (lf 7527082309176361648144) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1531270608053633044) (lf 117659421818926) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 112434676557187077582389300) (lf 1130512369261789222) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3211631) (lf 1153051257985663012) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 140750642249784) (lf 1106053)) (node (lf 1433745) (lf 9298023783451228373008) (lf 1433745) (lf 1433745)) (node (lf 1761493) (lf 9298023803242437673012) (lf 1761493) (lf 1761493)) (node (lf 2023543) (lf 138005084799032) (lf 2023543) (lf 2023543))) (node (node (lf 5167751181) (lf 900827139401121836) (lf 5167751181) (lf 5167751181)) (node (lf 66524816023607) (lf 8265006123018195828766) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305041) (lf 9371864829330008408128) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 1044912086343319560) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 157232243326990) (lf 13423108168) (lf 157232243326990) (lf 157232243326990)) (node (lf 581699) (lf 7822320299542938452008) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 138555109113976) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1108015258624950280) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 12248998395249496195084) (lf 112161729380396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943791) (lf 1044920335231418382) (lf 16040943791) (lf 16040943791)) (node (lf 3293511) (lf 1044949469739221012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 878296495001272336) (lf 140753998102584) (lf 1409359877)) (node (lf 12282405043) (lf 123154966773776) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 9371909858729212428340) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 1130538759554515012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 25840603750407) (lf 11678277678) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056381) (lf 117658348077086) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 9371954901322555981888) (lf 1876163) (lf 1876163)) (node (lf 17249067257) (lf 107756703105032) (lf 17249067257) (lf 17249067257))) (node (node (lf 319523) (lf 1008918477656555596) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 136350717116456) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257833) (lf 129752774959212) (lf 15638257833) (lf 15638257833)) (node (lf 3326245) (lf 936825693675880460) (lf 3326245) (lf 3326245))) (node (node (lf 3154468875) (lf 92368640737296) (lf 3154468875) (lf 3154468875)) (node (lf 8707854107422429315212) (lf 9150548925446248644652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 138004682096660) (lf 15906709713) (lf 15906709713)) (node (lf 3391835) (lf 140753058463766) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 8560226107782356140102) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 6420241643651337650206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 9150485880549023481910) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1062963871671484496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224988445433233416) (lf 1135006073083625524) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389140541) (lf 7822194198753371848744) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 9150593976835685220424) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 140748628738056) (lf 3227907) (lf 3227907))) (node (node (lf 6641602578041397330052) (lf 16643981379) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 114359611817992) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 8707800028486463782924) (lf 3408175) (lf 3408175))) (node (node (lf 11068532865973856059404) (lf 6715398548333900709904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1008921229187940496) (lf 9371765740242601426990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 90170355810340) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 7674728330355460833316) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205152083120300036) (lf 1144003926154002462) (lf 1153049061915164752) (lf 9740205152083120300036)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 9150593966940080570422) (lf 8523603999) (lf 8523603999)) (node (lf 1153058410315284712) (lf 1108015261108060268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3556941829) (lf 1144014369366499382) (lf 3556941829) (lf 3556941829)) (node (lf 12819292335) (lf 8264952085320225423400) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 1044943972181000200) (lf 3211535) (lf 3211535))) (node (node (lf 100616656707719) (lf 1008923977362178134) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399367) (lf 100067101294636) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 882790748511567884) (lf 15906676941) (lf 15906676941)) (node (lf 3350935) (lf 882783596854050830) (lf 3350935) (lf 3350935))) (node (node (lf 11745452175) (lf 9297969740255699828752) (lf 11745452175) (lf 11745452175)) (node (lf 16443416773) (lf 8265096203806836424750) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 1062940781927301158) (lf 139104664576213) (lf 139104664576213)) (node (lf 3195253) (lf 1098969576328593446) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 140750776483896) (lf 1597573)) (node (lf 1417361) (lf 7822320286348798918672) (lf 1417361) (lf 1417361)) (node (lf 1761481) (lf 9150485879449511854132) (lf 1761481) (lf 1761481)) (node (lf 66528440148023) (lf 17180876856) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524279119913) (lf 7527172388865490616350) (lf 66524279119913) (lf 66524279119913)) (node (lf 843877) (lf 136352327729216) (lf 843877) (lf 843877)) (node (lf 1720444884832141406) (lf 747675606019325960) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 999903581552459918) (lf 963880284506996808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9371909876321398472788) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 140753998102536) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 6641539514444890226704) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 140747891392526) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391821) (lf 140753863868436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 819734300642795536) (lf 9076689904751377694788) (lf 2483134469)) (node (lf 16308953267) (lf 9150539902853831098384) (lf 16308953267) (lf 16308953267)) (node (lf 1558312547588390986) (lf 9298276004821570879540) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 135805995245751) (lf 1130517868967493702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 139648580960286) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 112163608428616) (lf 1892547) (lf 1892547)) (node (lf 141304358772929) (lf 129749620015112) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 9371900844932887904296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 137998238859272) (lf 15638241449) (lf 15638241449)) (node (lf 3260711) (lf 738667308461096972) (lf 3260711) (lf 3260711))) (node (node (lf 11611234443) (lf 6420241635954756255760) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 9371954890327439704108) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941713) (lf 137999849668630) (lf 1941713) (lf 1941713)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 1134986279256612880) (lf 1153035867104346182) (lf 2617434119)) (node (lf 1098981675319574692) (lf 7527046288075924013086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305037) (lf 9150503894947532996662) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264583272) (lf 1130538760359821392) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731956877) (lf 864791188510081078) (lf 9731956877) (lf 9731956877)) (node (lf 499757) (lf 9371720700947792756776) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 9372081006510169096264) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 127550328602632) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 129752774836232) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424565) (lf 1153051256375050252) (lf 3424565) (lf 3424565))) (node (node (lf 15906218149) (lf 7822203192758487072784) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 7822320302841473335342) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 1062939682415673380) (lf 68727329415253) (lf 68727329415253)) (node (lf 3260777) (lf 1153030367264423972) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 918826693899681832) (lf 1153055658985029712) (lf 9597722763)) (node (lf 135801968418983) (lf 9371729702649489375262) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038111) (lf 9372080996614564446262) (lf 14967038111) (lf 14967038111)) (node (lf 2089211) (lf 1130537662861443182) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325167) (lf 100066832859176) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 117661971955796) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1044949469739221000) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 9297978762848117375020) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1130517865075179532) (lf 15906480301) (lf 15906480301)) (node (lf 3473729) (lf 1107963581578018830) (lf 3473729) (lf 3473729))) (node (node (lf 16040452239) (lf 7527091316375616405520) (lf 16040452239) (lf 16040452239)) (node (lf 65427317907479) (lf 9371954891426951331886) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104933028021) (lf 1130538757541249062) (lf 139104933028021) (lf 139104933028021)) (node (lf 3252619) (lf 1153030367398641702) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 140751447654456) (lf 1597575)) (node (lf 1581201) (lf 9371846788543219826704) (lf 1581201) (lf 1581201)) (node (lf 1843413) (lf 9371864822732938641460) (lf 1843413) (lf 1843413)) (node (lf 113039213253971786519593014) (lf 1130517868833275972) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 7527046280383705464964) (lf 1008913530458210348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499755) (lf 9298059819944828796958) (lf 499755) (lf 499755)) (node (lf 843843) (lf 9150539929242110165056) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 1044913185854963720) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100797073) (lf 1144024269602144328) (lf 15100797073) (lf 15100797073)) (node (lf 46734412161093) (lf 7896125290236420390952) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 9298276022413756923988) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 639588116658765836) (lf 3473695) (lf 3473695))) (node (node (lf 10920940896786378440712) (lf 7822131135164449013776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724033677) (lf 123156845821996) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960209) (lf 16844783636) (lf 16040960209) (lf 16040960209)) (node (lf 3244369) (lf 17180327958) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 900827137522073616) (lf 9002947964452679057476) (lf 4630814725)) (node (lf 31339638579221) (lf 9298275985030361579536) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 7896071254737473241142) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 1130534361642156102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 783713206245908618) (lf 918841538447507508) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1400987) (lf 9298167906335885885470) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 117661166649416) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 1044925280483049480) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078370853) (lf 14362632278) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 9298167911833444024360) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150634525732254580904) (lf 137999715434504) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162411) (lf 747674507715854348) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 1513254010118275088) (lf 7379508373079091216430) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2105553) (lf 138004279394326) (lf 2105553) (lf 2105553)) (node (lf 3473761) (lf 891802890870915108) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 1144021517400522768) (lf 9076861042636729712710) (lf 13355835527)) (node (lf 134153036538020) (lf 8264916051025648255006) (lf 134153036538020) (lf 134153036538020)) (node (lf 16980353229) (lf 123157516910646) (lf 16980353229) (lf 16980353229)) (node (lf 141303956300021) (lf 1130533264412213352) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14026940557) (lf 954863182198366262) (lf 14026940557) (lf 14026940557)) (node (lf 16980123837) (lf 8264925063722461151272) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 136353133035596) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 891820483057057800) (lf 3547567) (lf 3547567))) (node (node (lf 30239321546759) (lf 963886879429279828) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944845393964) (lf 138005219033096) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211577) (lf 1107963581577740302) (lf 3211577) (lf 3211577))) (node (node (lf 25841409253391) (lf 9371729694952907980816) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 112161863598126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867061) (lf 140754334023716) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195245) (lf 9076734923155465437220) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1155085) (lf 954855490918711336) (lf 1153055660595642472) (lf 1155085)) (node (lf 135252682399922) (lf 9150395795362336374814) (lf 135252682399922) (lf 135252682399922)) (node (lf 193520556818512) (lf 8265042170506912530496) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756268) (lf 140754334679156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777044238822162438) (lf 963875879145463872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223011896) (lf 9150404808059149271080) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798663) (lf 139652204838996) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 1107999865461932040) (lf 3277077) (lf 3277077))) (node (node (lf 8486285992611741450374) (lf 1117015860944044067) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1130533258238197772) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 1153049057485979662) (lf 3178821) (lf 3178821))) (node (node (lf 8781505959233624260750) (lf 9297978747454954586128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 9150404814656219037748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 138001997414456) (lf 139104664461493) (lf 139104664461493)) (node (lf 3424633) (lf 1153035864956862502) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 936856480001851448) (lf 548871)) (node (lf 1433769) (lf 7822284257551779889168) (lf 1433769) (lf 1433769)) (node (lf 1108007568553951430) (lf 7822284277342989189172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150688575524852891828) (lf 129752774836280) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5167521805) (lf 878297596391964716) (lf 1153056760375722092) (lf 5167521805)) (node (lf 31339772813353) (lf 9150404802561591132190) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321425) (lf 7822338327135587500096) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 747674506507681800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 19059408908) (lf 1144019869408149568) (lf 19059408908) (lf 19059408908)) (node (lf 1581245) (lf 8265006128515753967656) (lf 1581245) (lf 1581245)) (node (lf 15638257863) (lf 136354475212896) (lf 15638257863) (lf 15638257863)) (node (lf 3293463) (lf 140753058463752) (lf 3293463) (lf 3293463))) (node (node (lf 22542605918217) (lf 1144050655733727352) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 109962706092076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740300103782) (lf 85221681070094) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 3162439) (lf 134148203675668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 774698303698001936) (lf 140753326932024) (lf 7158066364012550996100)) (node (lf 7717953587) (lf 9371864802941729341456) (lf 7717953587) (lf 7717953587)) (node (lf 2040033) (lf 139650057355316) (lf 2040033) (lf 2040033)) (node (lf 140204444672215) (lf 1130534361507938372) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25839664226311) (lf 1144021519279570988) (lf 25839664226311) (lf 25839664226311)) (node (lf 1548467) (lf 9150503881753393463326) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 9371909865326282195008) (lf 1892581) (lf 1892581)) (node (lf 17249067261) (lf 114354578161672) (lf 17249067261) (lf 17249067261))) (node (node (lf 123158188507280) (lf 954875284275494988) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747322053) (lf 116559507521576) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757233557544) (lf 9372063005305799114848) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227941) (lf 1152999579327774732) (lf 3227941) (lf 3227941))) (node (node (lf 127554691580068) (lf 7084306408210998558736) (lf 127554691580068) (lf 127554691580068)) (node (lf 8117504253868195217548) (lf 9150539918246993887276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105583) (lf 138004279394324) (lf 2105583) (lf 2105583)) (node (lf 3424599) (lf 1044949469739221014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 954842291477176336) (lf 1153049061109858372) (lf 1105927)) (node (lf 64325255864341) (lf 92369580261406) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971)) (node (lf 9372063017957162926262) (lf 140754334302278) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 44531361898509) (lf 1008905283517022260) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575925) (lf 7084324435803647606824) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 8265096218100487585864) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 936839987327189000) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 15033172035) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 95669054717996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726059) (lf 107762541953032) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1153029266142167052) (lf 3457325) (lf 3457325))) (node (node (lf 11068316684945203691532) (lf 9150359758868735950864) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432081) (lf 8264961095818015064110) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 138005219033110) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 1107975676205924388) (lf 3228003) (lf 3228003)))) (node (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 8781695128555888640080) (lf 79791760605864921497911300)) (node (lf 65424767508503) (lf 7527055295275178770462) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338079) (lf 9150539923744552026166) (lf 6510338079) (lf 6510338079)) (node (lf 17249018101) (lf 1071986464089030764) (lf 17249018101) (lf 17249018101))) (node (node (lf 115460667555987) (lf 1116992774085738550) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953575607) (lf 7527082322370501181480) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 9371900864724097204300) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1107993268392067080) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 1117009263874179139) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 7084369473998944649260) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639757) (lf 137998104690700) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473723) (lf 7674593210272011567118) (lf 3473723) (lf 3473723))) (node (node (lf 1360147563759878158) (lf 98965710602256) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1531287650685304852) (lf 123156980039726) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 112434528969722038816768052) (lf 1130517866820010022) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3285391) (lf 936839987327336486) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 936857579513495608) (lf 1138821)) (node (lf 12953428137) (lf 9371810759746200797200) (lf 12953428137) (lf 12953428137)) (node (lf 16711950551) (lf 9371810779537410097204) (lf 16711950551) (lf 16711950551)) (node (lf 66528440377431) (lf 135248185573432) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 81000834017446539126980612) (lf 918841537910636588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136297) (lf 9150449838557864919070) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821457) (lf 116561118134336) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 1062926485121237000) (lf 2089087) (lf 2089087))) (node (node (lf 157236471259158) (lf 13422362691) (lf 157236471259158) (lf 157236471259158)) (node (lf 614467) (lf 7896107275837910876200) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 139654620758136) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 140753326931976) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 6198817656675055681552) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531337228) (lf 7896125292435443646508) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 1130531059349127182) (lf 17114718439) (lf 17114718439)) (node (lf 3342663) (lf 1098992666072973332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 12148170899) (lf 136349106503696) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 9150593965840568942644) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 140750642962500) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961376916589078724614) (lf 13087653934) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1564851) (lf 123155906297886) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 9298276011418640646208) (lf 1876131) (lf 1876131)) (node (lf 141304358969537) (lf 108856348950536) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 138549740404776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 85221546491912) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 1044912086343385100) (lf 3162407) (lf 3162407))) (node (node (lf 7181033515) (lf 9150341744470226436112) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898083468) (lf 9371909854331165917228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941737) (lf 138005084798996) (lf 1941737) (lf 1941737)) (node (lf 3473755) (lf 1108015258624950294) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764803079) (lf 1116971880478695440) (lf 8707800060372300988486) (lf 4764803079)) (node (lf 134702322573477) (lf 6641602572536254922782) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 9298059833138968330294) (lf 2056395) (lf 2056395)) (node (lf 66528440393785) (lf 1130533262801600592) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1225023080250851340) (lf 1144013272338382900) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4094074925) (lf 8264916056523206393896) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 9298167929425630068808) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 107756703383560) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855906) (lf 16644595832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 9150368781461153497132) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 138002668584968) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 9002947933666353479692) (lf 3457327) (lf 3457327))) (node (node (lf 11068532865973856010252) (lf 7379481334988652527632) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 137999715598372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178857) (lf 8560172045895129923620) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006739467) (lf 1144021518340046878) (lf 9076861048134287851600) (lf 1006739467)) (node (lf 11437512781245968695334) (lf 8264925058224903012382) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101321431) (lf 9298167919530025418806) (lf 15101321431) (lf 15101321431)) (node (lf 1024123) (lf 1130538762238869612) (lf 1024123) (lf 1024123))) (node (node (lf 5704425477) (lf 918841539252813888) (lf 5704425477) (lf 5704425477)) (node (lf 12819292319) (lf 9297969753449839362088) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 9298167931624653324364) (lf 7449944167) (lf 7449944167)) (node (lf 3244303) (lf 1098987168514752520) (lf 3244303) (lf 3244303))) (node (node (lf 127005875314855) (lf 1117010366271782998) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 7896026213243641315372) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 1130511268005314572) (lf 15906676909) (lf 15906676909)) (node (lf 3375425) (lf 936826793187803150) (lf 3375425) (lf 3375425))) (node (node (lf 12819226791) (lf 9371756716550672252944) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364932) (lf 8265105211006091182126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1130533259983028262) (lf 139104664576181) (lf 139104664576181)) (node (lf 3228021) (lf 1107976775717552166) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1044949469739221048) (lf 1138823)) (node (lf 12953395345) (lf 8265042144118633463824) (lf 12953395345) (lf 12953395345)) (node (lf 2040023) (lf 9298059832039456702516) (lf 2040023) (lf 2040023)) (node (lf 69826975260759) (lf 17181925432) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112711552835717) (lf 954857689941966892) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524816023593) (lf 109961766567966) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 138551351017536) (lf 876645) (lf 876645)) (node (lf 1720444884832075870) (lf 78069083783176) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1302673) (lf 1117002666804314179) (lf 1302673) (lf 1302673)) (node (lf 1663171) (lf 9371846801737359360040) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 9150593983432754987092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 639588114377064460) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999369) (lf 7379409277394614468624) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 9371864818334892130348) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 140754333843470) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440973) (lf 936838887815544854) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 1153030369411907652) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 9298113855443775946768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 7379562420672666271798) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 1130531063107223622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6420178585566483398790) (lf 1144009971319988270) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466539) (lf 8265096195010743402526) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 8265060189303468556360) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 747687700647411720) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 14227767331) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 8265105207707556298792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 16844488712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 8560027917512914272268) (lf 3309863) (lf 3309863))) (node (node (lf 15772000427) (lf 6641602564839673528336) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 9298276000423524368428) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248886993) (lf 16844783638) (lf 17248886993) (lf 17248886993)) (node (lf 3375457) (lf 8560036937906308562980) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 1135014318145765392) (lf 9003056051943247773766) (lf 4764917767)) (node (lf 134153036538034) (lf 94568603549726) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980386013) (lf 9371864823832450269238) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988264583224) (lf 140751448268880) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9731956877) (lf 12215148598) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 116561923440716) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 129749620293640) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7379508371979579588652) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 138004547862536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359031) (lf 1153055654421626892) (lf 3359031) (lf 3359031))) (node (node (lf 130303739076749) (lf 7895990169053459496976) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 7896107279136445759534) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 1130537657895387172) (lf 68727329415221) (lf 68727329415221)) (node (lf 3309929) (lf 8560226089090658467876) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11476787339) (lf 918841537642201128) (lf 1153056758496673872) (lf 11476787339)) (node (lf 135802505322663) (lf 7379508364282998194206) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587295) (lf 7527172407557188288576) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 7822239234749645635624) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 123159530176596) (lf 7986864231) (lf 7986864231)) (node (lf 3522833) (lf 1062963868517138440) (lf 3522833) (lf 3522833))) (node (node (lf 127005875298439) (lf 1144031964036055126) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044949476249747652) (lf 9371765739143089799212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 1044920335097200652) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 140747018272782) (lf 3506497) (lf 3506497))) (node (node (lf 96218744414351) (lf 100065222246416) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 9372080992216517935150) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205941) (lf 140754334040102) (lf 136905641205941) (lf 136905641205941)) (node (lf 3277175) (lf 8560226090190170095654) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1062977062656868408) (lf 1204363)) (node (lf 864786797510852752) (lf 112159850332176) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 16711852233) (lf 116560312827956) (lf 16711852233) (lf 16711852233)) (node (lf 113038991888536552793096246) (lf 1044942876092203076) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 918828891648401546) (lf 1135001672419213347) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1007677) (lf 112160789856286) (lf 1007677) (lf 1007677)) (node (lf 843811) (lf 9298113881832055013440) (lf 843811) (lf 843811)) (node (lf 9445881521099733975230) (lf 1062927584632881160) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581201) (lf 13690830883) (lf 1581201) (lf 1581201)) (node (lf 97926090784102505085681668) (lf 8265060171711282511912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004648) (lf 9150593984532266614870) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 7305550241306580729868) (lf 3490079) (lf 3490079))) (node (node (lf 11342766245) (lf 9150296708473952649232) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 136350985551916) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 138001863180308) (lf 1958125) (lf 1958125)) (node (lf 3391829) (lf 891820483057057814) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 918841536031588368) (lf 9076734940747651481668) (lf 11074117765)) (node (lf 64324987412517) (lf 9372062961325334003728) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 8265006136212335362102) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363734) (lf 1130537660177088582) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 783713206245908614) (lf 954862087988478004) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2056363) (lf 9371954882630858309662) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 123158724870216) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 1062939679260966920) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274378863047984037892) (lf 14362001475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 9371954888128416448552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 91269867290632) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 7674593209172499939340) (lf 3244331) (lf 3244331))) (node (node (lf 24741897609229) (lf 7527046280379342618640) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791060496) (lf 98967723868206) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1153052362330144976) (lf 129752774836246) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 3490145) (lf 936838887815708708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 810737553727979550) (lf 1153051260267364422) (lf 13356032135)) (node (lf 1499191) (lf 9150359766565317345310) (lf 1499191) (lf 1499191)) (node (lf 1135030266232471756) (lf 136351656640566) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905775554793) (lf 1130534363923857512) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1712273) (lf 963870386754863158) (lf 1712273) (lf 1712273)) (node (lf 12685058221) (lf 9297942731852075089960) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 138552156323916) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 936856480001851400) (lf 3178761) (lf 3178761))) (node (node (lf 30239724199943) (lf 963886874261880899) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944442740780) (lf 17181138952) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3277113) (lf 6125057700878335901710) (lf 3277113) (lf 3277113))) (node (node (lf 61026049810471) (lf 6715425569931664982032) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 7896125293534955274286) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 91269867438118) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244397) (lf 1153035864822644772) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140957195) (lf 954870334661230632) (lf 1153056760107286632) (lf 1140957195)) (node (lf 135252212596902) (lf 9297969747952281223198) (lf 135252212596902) (lf 135252212596902)) (node (lf 23623114846) (lf 9150485886046581620800) (lf 23623114846) (lf 23623114846)) (node (lf 14020088513050675347516) (lf 140753998143606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 9297978760649094119464) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 123159664394326) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 140751447654408) (lf 3326229) (lf 3326229))) (node (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 9150449846254446313516) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1130537656284774412) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195205) (lf 9076861011850404134926) (lf 3195205) (lf 3195205))) (node (node (lf 11745468585) (lf 9371765723749927010320) (lf 11745468585) (lf 11745468585)) (node (lf 14430134471) (lf 9297978767246163886132) (lf 14430134471) (lf 14430134471)) (node (lf 139104664330421) (lf 114359611818040) (lf 139104664330421) (lf 139104664330421)) (node (lf 3449251) (lf 8707908129171172032550) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p26375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a37fc26707da464c7ed86ff0b86193c3b687f90c3d464e1ef83ed1f023f6c0719192a3830b7c12d51b78b8a18fa377c6ef237146a613191a8a1b704d486d514d8c3e46dc39c478b8c5e09fa19ac31306691bbe05886ef0f151c0640187009faf45347eb51bf84c6059a1d0c31300820e82035c12d00d51e1e3c388030dbe013c8cf51bd8a7e156a8ddc04b1f2d1fc60f886d08747013c03443a187460cca1cac3a1072a114a1b7c3150a0a0dbc3f8519fa33e01a28dcc4f9228d188631084c284ef09d413b82c2a36f1db43fc417f826a05fa8dac6e100c946ce283836b09ba14f23bfc77f00c946c603a80d7017545362dc8fde80db04b4026806b89fe4532000c06b000201b28d7c30b00620c8a8d6d0b90e3144f60dc82c28eff44f43bf51ab825a13fc1368166a35304b428081668e5f04b413181670e5e200c36f806aa34f08e414c51a5832e3efa8c6d18d0e71468e1318653048e1d6c8bd51a1801a007427383ed0669467e0168f80a3331e348cc851ca33b110c1d2519b898e148a8ccc7b50fad465e8a39195a25a1f3a8c9c24701e5170627881970c3e0a642e082390c0d43a602f90e8a323171427384c2a1530c4c8544003809603f40018068a31f09b48bd518d8eda1f6428f518b869e0da429184cb1f99462627e83f70681461e8b4804f230b1f5c03482818f6a1b9213fc27f055e0a028c1c4db0cd214f201cc12b0071460630082310c0945ee096917aa2ff04b4132818d02ce44ec292517d8b321ab434f47338e661bbe3fa86eea2f713d402a8166868b0c541a25179825a038c131816701fa1cd41a4c7e70e09097602e834884b309741538258a1b7017c86d5177880a0d128bac2cd058e0b245b15173887a10dc178869ea2e318a4884516f826600fc0a6460b88ce447a302c60b095618128b6c2ad054a1aa4350516b901e1d1e3f48746993f17742ef8c9ea2d313cc29151678356079a8b2c4eb02a9458e03a8098a2c317143014f4d81123d328afc2ed04f145763b687d8827f04ac01a81c5027d456e03a809c8c8f19d433986c28c87190c2598646a2b302ec0da807503b1455e410876b85461dec3b547598ffe1d628aac0750135454e1e985ce8fdb20143f6515180ea02e28a7c137036a009a89cc04f227145361328166a297006c26151498a02451e186833ea28b0c3402c8340a28704d428784c2a283429c36f4a37946e27b42ed89e8946f17742ef8a36a27f019c392c725227b2014370513ba14e1f3a3cdd12d0f3544e6186833f00ce44de3c388030dbd44d61b183571a9544ce70682431b5d44c61f1880d0f431ffc3d04809898619dc2e584528daf202436b87b908fd1ff640686570db31b643fe512f859a19fa190c30b064144b64018786a25710fc22883a6a25304ac09f467f8cde19fa2e3c6770b8d449e18584cb06ba0c822e3c5c708a500e612184cd007205023adc2990e5e200c3ad51258bfe1a22891c4750229028e23b82f70d41027e04f800f014544861db80cea23f445c23f511d88b20c9c1d345fb8cea11cc31d869e8bdb17ec2f684c2a2370b5c2ab8682a233120488bc3010d6b1efc3e087768d1719d417584710d6a1a7c28582dd08ae1a2c2a186caa22b11c433a86b522270bac35047a78f4e1c6a888c45d0d151b2e33986890d16171427084c28d93002c36586c8a21f20543db510d89ba0cba885c4cd027d4426178869ca20f105487847f1880a0d2a3afc479024d1b4609a8509034605f2363c75b0ebe1b1c36887f10faa126630f84990a4544161f483eb08a5440e22c83aaa20308b413d50ff859a0c023aed0f50eb91a8e33a86a2a1fb1f9c3af50fb862604cc0218026a1f3082c093448d891a0e641e6439f89c60e7c19746fb900a1bea3f1c8030fc543de275804306651e0e3da8782a1eb2014392472d8b8a191236ac50721e107be36a872c80f7040c03d41eb83de07ac16150f3862a0d1a878c315069143be0618126a1d30c5487745c9849e13a42e486088e2f43a438b467d8cde19f20c0c6750302143c28986a2a1df14541a450ed826a0602875c5db0dae202434050e9902e1eda873c3150699439618a85150699438e09a851503011bf63f386fc8fbf1fd43ef50e18b8a180286fc6730d154376402877ea1b714540bf50d98f6e1e9640b87a4a1af42e43dc474590161d1286ad0a30f711e9e36c87a6a1a711741d650d18eaa1ffc38750cf8f721c3636b870d02091a7633a869ca19b1dfc40287d0a19703fc08180b8a193129c32050c78db62042862c815100d42f616890bca1870a0c15b81fca18304dc09c82c2a17f19cc171857d0d191a063378680a17b19bc2ee8680a1771dc485cc80b0e1942de85682fc8e7b1b1c39e81b0a16b0c5c18c845287fb0f3c1fe50b3812e051c0ec50b1845a06cc16f82c2a15f19bc14985dd05fa19fc856d0a30ee142ae1118270a153139c19a50a790061cba05fc07d019d02f605e8017017d42963b782fc8ef3208417e86dd8dba1de23e2c6c70f8a12923a7c7e90e9d1d2e40b874aa147202c40450a18602044484fc76f213b205c38b509b903e1c7e3e0871e902b205c40a50998602425e40a88170edd42562338ab0a1270b2c389c301010a1ddc08386db8db61c4a848d0911726021c4e35091810a0234512508f85960412846c37d0749422e2a782bd08a5) (q (ReplayFast.packedGroup 6 0x45e6896914681f3038c07c51778612049a3a0c7470e8145b623f87530f71459611682528f5f144c0be461f8c3e1ebc3ea4fd9846a3f628a9c1b9098545268cc91468e5b1414396513b870a449a292d1270a4a0ef2892c2f10585448e22b8684a237131c28e51158a1a439a383c0550e0d444e07a86c8a22311541d2510d8992194c2914fd7806e3f5a885c4d50645149e282865f236d14963ce8780892b149c24a8524a1ef01bc36447e78ca21f9a871c6450c7e0bbc861c477022901ee1bf807aa17f0bb48614fd3870e0c827e5d0cd0f0d205e40b8fd306ba3f2a858c787099600ec3e890dd064542ae2799146a11714341a543c18f360f027ebc387224d205e1ab83511f9d20164028fd68a6f14dc33286691017173c261473381621ccc0b248058f1e1c240b2480383e61ffe287817c8ff31bf400547f78a2a0d2a3fac50706951fa605586c88fcf13d48bf47dd86b6461a397c18b0e5d1b1e27a86c68eb701343ad4181826a06023e6c67921151f2e18987f88f9301343ee47c7862646423e0c30d23111efe02c91a88f6b04ac88547b38cde446a3d8c67322491a2e3459114828304ac0a0431f86160c7a192c30b06491dee14290aa82d304b40b44163825a058a1a0c30d0681059609681648d2719c434946958ce21a52348c6710d210cf6186833c8d0719bc34146978ce21a5a390c77b0e411c563bd87148def1dec37b47658f821d923b6c7c10f7d1b3e3b686ce8dcf1db437346d38f6a1b4a3c6c7b50f191e663f487988f231fa43c8473b8fd21cea37ac7e90de91d563ff87548ea7202c3a9473f90161cfa3cac80b0f291d9e40b87668eaf205c3ab422b8fce08aa3d7c7e70fed0dee3fa837a83631fd40d8479d8fea1e72374c8050dd11b1640186c4894b1f3425247ad8f9612923d5c7c909491e4e3e384a4886b1ecc21a47698f5e10d23b3c7ab08691d963d884348ea71eb421a437b8f260dea151c76905451d063b382a28e7f1d94151422b8ea608aa0d8c73f03611b3e3a081b080171b3c00546cd8d9a002a362c6c500151b4e369800a9fbf14341a24fdd80a646e212ec31504b93f6e09991649fb319dc8a9413f89a604fa7ebc05922913f46238916c9f9b03fc8914fbf8ce6444201cc19300713ed633a9112873f0c4c1cf4f9786264432073c10101cd173e33b85ce837704dc0dd469b8cea1a6a34fc6750d3d1a8633a86a082fb04d40be417b826a05ea1c0c31707010556099815482a704cc0a9414f8266053a0a8c13302a105e609a817886630c4c198433786260cda2a7c6790a9d1a2633986888d0f19cc34346858ce61a121a5c315069508de09c823687bb0c641ee414d8266053208ac0ff02291a36339868c9f030b64340433386260cca197c313065d1fc602d87f08bf70bc42fd40a38cea028a75dc05f21c52ce618990f6961f117485f47f9873a0cca2e0c027096a05f20b3c4f5025a17040b34347862a0fc41a347618a1a43c21d0c4e307411ce617690b08e131db439c4707831a2c3a37fd13b0a411b960c691a28d8f0634328806b0b8344ec291429b89e6099c32883f70d8e0a6a19fcfd71d76469475d91bb067d0fd62889176867f3efc75d8f81005a0cfc1a78fd706c23f341ad8fd10dca3e5c07183f507e210147ee84f104ce1bfc07e87090e0e1db43da87f90ec2187c2e18fdb09ce3f7c33385c087eb0cfc1a78fd71d760d6c7e88fbf1f020d847e68f97238e0c4c28c834b09da144428a8fdd04fe3ed40d382670fba45e48e483f307ea109c2118afb15ee11f43ecc3e30f721e7e405879e8dcb0c4c7eb86530ca23f6c7ee91a1080a14441a54499806201a21a6d0bb05f50cfe75d8fd7067e0d341f884051fba3e5c7df865104ce473c278849886470c2c191434d869a46ec75d434d9f7e0d348cf8eba869b3aec8dd834c8d3304b40b3434d8dca1ed439b86e70eda1f6419f83151fae3e5c34c8b0f1f6a017c28a834d06963f74278918a961f04b427a91be869b0d3419f46998dca1ed439b86e70eda1f6418a8fd70ca23f7428891d30d32097c7ec917b09de3ed402f834b06d23f343c3c4cb0a410cfe7e88fbf0f0e3ed47cb8ebb009e3f5c279830d23521ce43b6878f067d1e1e75d804f1fae13cc18687871f2e469c7df8fd723ae3f7432883f7167210a458751d79f7e3aec02791d70eda1b9c8cf51d78a263f5c279878f0fb246e47ec85250d333f5c32586531fb63f7c2e286990c7d469e75d804f1fae13cc18691a70f0f0fc43c38340a3ab031403351a79d76013c8d3919ea3a73f5c32586530c8a17147ed51a79d763efc7cb8fd70a32069c027830d0dce1b943b687b50f1e1f643b091891fba144c8e99169098a13242658fdb1f9a19842e283ed0c8a181c12f91a6a3a73f5c28c81a71d76013c1868f970dce1db43c791891fba144c7df864b0ca63f6c7ef85c50c7e1a647ec8ebb009e1b9c3b6878f2371474606c80bc89331f643fc8498a39f1db43738709000547360168068869b144418a834ca39743a413f51c99f7e0c547eb8f97238e0d2c28885151fba09fc328826715f9471e7eb805f23423ed48d18fda869b017c1a650e580be43928e2d0cd22d14576373915d0a41470e8ae86e6a32701548bc47dd848e193c3ad4763900a1f723adc18b04ca1d6c03546eb90061baa382c8170ec60a8a371c7050fce) (ReplayFast.packedGroup 6 0x1eb28efc56f0aca130a8eec4692215476e2e88f80a3b30b4c2f18680a2270b8c88951d582c609fa8e4c14304a546ee1168256a363110c1d5518ba16e1a028c4c46d200545e617e90ad0d050ff623580f70c2a0ff28b5c7590e35444e22b9112a2bb143c0bd5151902a1a5a119c23307ab0f5407351218e2a1e8a400c6dd1001444e35e90c4a217184434a51078ba2095a876c15904dd43162b990dea10745ac0e450818a220d1283cc819214642f2837c42d07c541762ed8680a093176c7c0481fa18a1a0240dc6570db2206a3b2c765103d409630d8694a007184c34a4f9b9f360e327f1c2cf011a03c40844faf8db220327cdc7990e213e4e274814e9eff203436c865a9ea7183413e4f0d89be053a762c14f029a129c006817c9d5702240548111224239be37a871c8ebb1d74737805900ae3aaa737c75d1d8a0154757475d809601340278f9a8e4b135c122875c800346ec39280008f6b016c87643af899a00bc37086df21ea429c3da8141075e0b3c0d584f5009a0ebc34c82230e7e1d340f34e6d88e21a7a3ffc05d0ec11fa620a90e68e030f84885416380b61ffa07cc6df0e02429c370812d2372098c071849d02c61fa407c4011a31600423e5c76f06011ca627587ca8a97441c873449f80820cc219bc4eb00860cda19ec1bb058503862a581ba815f451c19e80af093e444a06ac4b90952181a008c0111f5d023e015804923a900460708f0d01aa3d4c0158011009601a43948fe31e1a012c07080d51ea64204047907909de0044370828121ba1f5c736906f2392100c7eb905d098a13248249083008646241f683349cdb0a043eb87291fc60384840808f20f213bc00885210f0e1314264904921060dc41f687cb80860cd2394cf0d01c203547a99081011e41e42778011099a1484025802b2309100e01584ef0196100a246d0cd0641100e8ae806681c3023c83c8faf01c23f8c266848c81c33c347d7804b01aa3d4c1a7808f20f20d8c837835b20ba0d8482480e1005600447378e6d16720e441cc839d00c643cc36f90a70805123606a8f53069e023c83c8f0d06c641bc1ad905d06c24124070802b0022012c0318f0d011e41e41b0904906b641741b1906f069e03547a9802b002239bc73686e10dbe43d4853814108061234394839d072243c425384b10666003c1c0472987320fac19784e71f2609248414403811e41e48408f0d00be0174201448d9e1a023c83c835b20ba0d3c8794403a006467c7bf439d88060ffc22940e19e1a39bc73680c3018a3dfc02e849121e612341e6840307fe0e4422940d5811e41e40088f0d01aa0d3c1b1835b06c241bc82e904900820e743e58b39066213142738fe307be420c0178f931f5e092407187290281035678680d500923dfc0269003008e07c48d840d5811e41e406a8fe3099a47640088f0d00d21b8487a8141204a090c7c940d5a3b2004478680d51efe012403480d523b63dfa06ac03f026647648bc905d062a023c83c80111e1a01d402e802701c203548a8810b23be01a436f90a70e0247741f880fb1f5d477e786804b1f5d477602e8f0d0176439c0ed851523b9476e7868049007e023c83c90810dbe0a0485387d723b6400c8cfc1e1075d1f2e1b387caa2f34204047907909de004478691790186467c89c5179a2f2010401f90491fc63e4c0088f0d009e477c14091cca3bf023c83c84cb00221cac8dd9024a3bb0ebc80151799e1a013c840801122f23dfc7ee878f0dce476403451dba102023c83c84ef0022074c0cf8151098a13a481285230ca6420a8eccf0d233f00b47c951799e1a45e40178fe303a6458a8bcc08f20f23c34027908109de004403491790dbd1f2e02087ca834306848cf44d7848a135a8e9c4d90641135e26b81409fa713647e951cf89f2472601580cb2271471e1be854ea38b08b413e51bf870e03644d5475d8eba0a62394c72901e520160ed8804a10f098c57846e989f6013406481e100ce45040b2408f8b72421a008cf0d011e46fc83c8011238a3d4c01f91c680230034008800f1e1a1ba478690fb238d47168df90790052003478691cf1e1a1fc43688f7f03b6012403780c500ca1b7c37580b0a37f4764786408fa1023c348df8f53011e476c8e28fe303063c347378e6d204a062c801919f00be16ec82e835920dd47168e28f0c8dd316ec824835f20dd023e786802b239241748e98f7f0092031403286e10dbe1ba437591db1e1a03140378049011e3f8c0c3900300be1b440ed80b0811f3c34015818309be05440de808f0706477482483870b7641ba8eec36b0665474e78691dd23a641e28eec05d03063c340c7900303e2475e28a817ca3933c348e48f7f23ae476e83c91d9832e40928ebcf0d23a71fc48e7d003031640928e4c02b018a44da8dfcf0d237e471e7f191c58322409289bc049226d46fe81281831e1a065c83c81d3234544de7ee913700c946ee01d8243028146e602a82630d3146a62748152a34f08b4176827ca34b129c87851a389be05428cfc50909be05fc0be81530e7205428ccc4eb02a5455e8ab8692a32f13ac0a8519183a605428c5c5a7210d1ca637e8728a3130d3c1b4878720910ebe27a818f02c90ea61d4843b075d461e26591c51fad43b60fd850f21d91ffe0fd87fe9f973f2c7eb517f85de09f21edc3db0b9a039a8bdc4f3232d))) (q (q (ReplayFast.packedGroup 6 0xc0a376c47705ee1a8c8ea83708dd7044473780d08d9301bc01987f88c4b11fc88786948c4311dc17b869e8a4b0bbc13c44fb8bea1a1a26cc2cd20b911462be8fbe889b021c083440385ea164c34e43af8c4a18821cdc2f708ee028c34f858f0c410dc617b90c286df017c1b484050fed0dae01784cd0fb90d9e289817e8183141406041658dfe059219bc26302cd0c7e2f98688850709f475d41d7803a452a080c4cb064103e61b3839b16710306332853c815f00fc05740b18086023a024c0010b5e02c40608048816304046a88d3f031a350a024c5b50162060c0478043007e00a409d85af01f201246ff81971c9101260248d8d032e361a024cd3308a210fc1d3804903ae35dc70f8da500de0e1c185835f123e46d20ebcd33032e35a46fc838709961dfa07ccd33005235349188d2f070e35446a38524816302c46a180f90b5e3542058c0b10b5e075a058c5af0161040e31d82828203040408141d79c0606546e640b1832e02c2081ce03031e377a080c197031637a207cc193032e34ea058cd5103223742057c4e503ae0542047c1d523e100060008e4d01fe037c2488127061239c202cc4e706e100ae1aa91468003381c0008313005635ec02080af016237b46aa831f00b2364402480c9011e37540178dbf1b5203e403140af9c0e355471c835900b23644064808f1baa00bc07f8191227213cc27c85011cb6399c6f681a303e6291c56d80ab015d02c60808103026a017c0134001811e375471184d90162030c6aa835f063e36a40008e06863f023c19b8dd481630ec471180591b22023c6ea802b1af602c40de8d5501920d7c024831f066f0644703431f89b200f489f912880b30c7c0158d7b01ae023c6ea90cb1aaa016c6f681871c72140402c802b1af6035c6aa835901fe201405e431f805635ec1d880d70162040c07f805d040602da058c451087e040c04f809900820e92047c02b1af600fc08181d301b60262015c08f1b2202c401580c11bd902c60588d550762114421f807d07560d3c1af8b391c4500ae6aa86c901623554065808f1b220ec4228843f00fa0eac08081030056396c18f90fb034a46fc711431f809a055c02e872e80573554065802b009a019c37090dd01620ec4228843f00fa0eac7eb8e2316720ae621083368163355401580cb011e34b46ea80b11cb60d8c0ca84cd057237b40268403075e019a15cc08f1b2203060f880c0816337540588e2305720af403e82ab03b20c7a15cc4dd062635541d88451087e01f41d58447057211341a783590e660ccc7cb8e390f9a0034009850706de0fb4405431f9aaa032c0478d910762114421f807d07560dcc06c923c8163355401580cb011e36441af8fd30f0a1fc43738ded009a061c033408f9aaa13ec0158049018e01bc1d88451087e01f41d58e07011e399c37580b10dda2b2c0cb8e5b06d6388c185838706be247c18f8da886d72ce41a7836b226e38e2565c3b108a210fc03e83ab0202040c58c83871c462ce487d834f00be473c71c46ed80fa0af415581d91baa064458c808d15951bae0cf81a31baa359472d408f9c0e13ec01580c700de1ccc0578183033e068c0478dd51cb61b8487a80391b5102be0f980491b1638e46df830d00ca1b8436f912d0dd602ba058c7890dda012405881db1b1638e41ac8fdc89f737b427d86c98316381a27dcded0092031c03784fb1cce1ccc04791410d911cce1b185a31cb51b2603780491bda36fc096802b011e1b843998699093a1b240718da88e67098c70344fb83c213ec399524f884a10441a2477f86be1dfc190524d88da0442925c4c7031e1482060c10301fe016c060524983120cfa8ebc2d90d05362e02f91d69acb0d8c2668195080534ce6998d65018a031c6a64d659a5e03246b94d339a6635940658d8aa48f03fc09350a5a13a4292922c359239d1cbe6f68dbf1c72381c726850106b21cba3fcc7f901e5490e2809192a48318bc13e523f8d4a1a2291eca11011a26f28dad1b5063f437436480eb063d386e2f485ce86e30dc491e4d479a8e0d841b18e1a9a8f35341ae8d46a47b0fb4197523b897215fa91cc4e306e20e6c1995237832201a25eec1e117b948d6258857e95c7099457152338096018a918cd47008634ea14ec467053948be202827c9adb48bc1c483851ad948be6b9838b1c351ec622d82e10f6148b604681068adb158c2b684c2a4570bfc3b9c7590ee548a618983170749489e2b58561098548962f785fd0985488e23291e72443443c23f46078966129c303521f8ae20eb290ed2132437435c23f5219a426485e86b8480a42b120c06786f78dee1f0a14ec111039f1c5c23f41cb839e0a740e5521385aa02140835211a0723bd41aa904ca41f0d441af8ed0a41b0d7c1ae8f06a41741047748363208d482616491e4a40f3afc7f0818f1f71481625c8608a407189c239869ea40305ac13f4c4d8d62164c9004c158c7609f25fccc4d182a0a345fc4c4d85260a14626520185ea1a828ffd0a3209147f684b8694a3f71d2c0f151f98a2605ea8fbc2dd21bd47d602d81788f5b1eb440651f384761c128f8c4e502a147be2e583dc8ffb1ff47c051ed89ca053a3a8c6290d3d1c7e38f8750a3d705640f151e9829e13a4272868ca3cf119480151e5835607328f1c5570cfd47862fa86888f5b1e841f346d38da6) (ReplayFast.packedGroup 6 0x6b62e8825880eb0b3403a807186020b7c0de877124ba42e48518d3b089a3e043418071099e1b3a03ad0ff0eea1cec3b890a30ede20540d48075042206b48ed8259027638e420b8c5d10162cdc0ac8ccb166e0a2c0ef4e3998e2334459f828b02b2077e0308198835b0b7c0d481df21fe1dc485182df059a31c4693925d09b21a0c68d81ad0c2a35de2068d2280eb0b7c0d4867b0472030c03a82110852077e87f82cd0cf61b0c9168f7723ea3e747f88d7703be49726bbc77121461dbc40a90290d26168c13686812046193463647cb845a0b7c166927306011c3690f81048bb31c343b841a98bb216040d490ef045a14940ab8371014a2f9c0f48d7721fd06a60d485d90b020b3462e87cb0e262d32703c77106011f2e166866f24be2e7438590b903561d2c382877103ca098417d41a981860b7c0d4822d23a906a687785d9227e2f9c17b867501fe163c2c58581059a1f2c7e6830105be4304061876f0ee21d2c85c81e703520b0c118910f1c7249223e5c2cd0f960bdc16f867501fe430423b858f0b1616043a581e703520b0c1188e0722fa084430691bf2322130a8dfc8e50fc2220a8c8c1492321381e118858f0c8a226e2d386208bb31764937822d182a226c16683010ee2381c85c92669c0f1dbc3b8909d217249b244dc22d1cce149431c863302ae04d41b891bf014a2f9c0a2c2cd1cb643fc3b787710e96428c48f8e0703c61a0434182a9172217442a891c704b2051444d526f8bb2030c93790eea4e7247c3b852718d5a45c2937c2df045a06d22ecc5d924c549b69348e2324d7484c5d55269a4262972933d213169949969098b70a4c70b34930c3010ee242e492fd2131739494e07b846b213f0bec440d09f021d1f863ab874b02b20a2c92945d9a1de399c05186ad0c1a17620d6c1ad035e0a840978771214642e43b78757037a0b347c081051a76113426780830422156c91687db04e243b4137805501c6220436245d9859a0c043b890a30d060b3418085d918ba0b34180876f0eae497c68382a1051a43b41088b2a8bb31dc485190b905be06f45f88f811a76113492e85d900fe1b3e2a086cf0fc2156a92fc2cd06020b7c92ec7710ede19bc48f925b84421c1292cc2a103be09ba92bc2d903a204128cfc0b5233d49560a38258a49704ec1294e238152388a8dfc525237e05f28eac127036b0bc433a80ff0a4a0b0c1b881b500b602ea0e8d0c71f0101d66118dd523aa01d40e88126a41348248e9c7470e2144fe052837083a310a489f8429042207442d385b90b7a474c916d24b245a2cea925c297051631b28e9ce670c1a0b341808771214642e43b7875705be473c92591d30a220ddc193891f044249548768c6d09b2319292acb3b09b22cca8e9ce6705be474c48f5253a1da494615081e2a4972fc426c842117d9473e2268cda916b113462941d185ee03fc33a82df0852028c310858f239e08c42e282c303a2095244dc89b098606ac45a524985be15bc0a481d880eb01d409351fb923e1c6272dd0ff035647ec3b74075845a1494178827d0c720dc402d817d042210a405d807900ea492472d82cd21fe1dc48518e0709b22e445d283c32239492672d8bb0a47b180412b523181760dc28ead1d50852080c89fce5b16e22ec41468421227d48b61468afaa3ab37548ea8c22a43f42ec18051d5a3aa049a8f1d09d0f954756116852503e20dc27fcc5931ff1474e11891cf882a19120c0c181237f016c1b847b58f6a04528dac22d123d0af615b82a9057a454a8cfc0b3004d465e15b82a904ad227611885ce9137226c44e84c29bf337e434151918bee09628c3c4db04b109a62fb866c821b078c134810ca2ff0b5c2ab868310221b6c91651798ba2096a726c6391c99454e86091530585452e01f91a2a28300fc8b1513f859a2ec45d290b709b144de02d817ea25342ec1814ca3881a328a887c1d70986008c05d510784620b0a87dc0a90221432e07b810ca18712ac2538644a15f361c12d47278fbe1c9a812c2c3218206dc2614fdb9fb62f9a7fcc0a3024d3f6e0548aae9fa71dc485c8d3a9f9749247fc4ebb8b96130a738c2a103c939be03b81ba9ccf11dc17b86a28b2f165c2614e5b9b9a43fa726c633098539260db91c68ddb18a43768629240138e603e8d3a9c4711ac0884e1f85fe1dc4703d0b90899380e2ca91c69bff0b343d98df990261b741804ded836e153a6eacd29085237526f4c03f2321377e07b846b021d37566938dd50bb6108468d4dd5995a2b2e5658f809ba311346784dcd8ee236fe85c92129b53484c5da4da5a18e484a6c8c4c30c5a36360ba827a9b0f0adc0ec462d8c4618b42614d7b83ce35de3a5876e8b2308b48bf458d8b1a16442614d6989ea492a6b2c2cd22f11bbe02986ee9aab0d5c8c34d5186ba3f2a015c04f005530561788c149a9b117490f4d47809a467a115c13104551b3e09786ce8e7b04bc39e41b1825e06c21bdc30f06f5350e16a922c9a7f11b434a44fb85c213ea69dc2d9020d00f601e91d28e0300ec3804d3385ae478a1fac31507e91f0602b87c09a5f0b348574d2d8086465a3fbc05f0fed2c660218fda95b70bfc85d922c9597204c36e90fe923f428c8838f80901711a4812480588920fba3fcc2c905f51fc6232847e8f9b1acc7da477f88c611fa399c5930e5f1ab405146ff8516)) (q (ReplayFast.packedGroup 6 0xc247be448d82b2123474a472d8b1e1a722b1c58b0ac512360ac8f6503223d7a19ecbf514de499c8d6924c82fb046419e84e91d3a05440068305049e05f48fc433d818613a474e8151001e003405b803f060a04ec0bc833d091a3f6c74c872d18ba3a6c7b88e971eca063c5954e9b9ed22caa396c6b30b463ed434e84730e593a6656e8bc7169a2fc4042828f1e39123659586cd1d3649940ac8f651ece16ec7b4433d81863a742748151007e003c00680b7060a00a41278d2d02760b6c360848d0cea198434f869d088e162c19e448d82f212342a885b50b5e3a6474d92651ece4a340b081591ee23c747b68d511edd3a665a69267010a1c443a381ca891b192c0bc86cd1d36499474c928d1ee63dc478e8e971eda3d9426384f506c214741c5848c9d3316ec74c8f1d1ede4a3e0658e96a4cb4994638855d15094a367b49269967a2b3c524866f05b2484c0d5810d0e153da60ac8f69032e3a5274dc0a9157a49a452e82d90e2202140d58747038d3a660bc85bb07523f6c7b38b2b031605647418e9b1d320e1c6294f679e363d9c0658e948d9b2fd453786cd24cd455e2819156a517144c33647d38fbe1f4a944c2df0bfa15e4343528785b211327acc2d902091b3e7b282671eb11b36385909d0d9d06c60d886cca50b31b43088c6aa5070d4c775463585b218d233fc8130cfd4a06116817d82fa144c13e51578a0a1a8a130c26122ad3a7610992789d273a4c74b81931d39357e6ca8d5f018a360293fce171cca065c6b1527d8a26016c0be4f7d9d463df40cb8f76a4f7141432043dd87ba114a8abc26503ba455a7ddcff11d9a06447dd5279a4de324a93bc5810d4149d61738278a3f308b413c515da2ba47e434e526f85f201c2936c6290c4149861c48682a2f345e47c04c6f859a1a020f5c63b0d45051652e8075169901c603882cb24c101c603881450bea2c3c0f5455f8bea06d617091ba828b01c433981b5028a01c417081b5045a094c0a182570bfa17bc33980c318dd15768d68074892f157c24b855c836b080c10881b48d274964349525f8596387a0dac1b5245a49761818771249742e48d8c2cb020d06d603881b5245a01f42b98d8718ba2f9c181813b0eea1cec8d880c5165647560ac8198a3631dbc59591b10fc1158e2b191c6a39f1c2c90947b58ede1dc4382874504421ed26c3c2df1b0e094a8dfc2c906013fe62fa82e104ad3486178862904f906d60da8071237e348416585f5161e3fe467851bf80e206d435284fb0ac215ac2fa82e10d1210dc12c825702660abc34f8949075d0e6e051858b073501c60388d088a8f151c0dd4431a13a02a40868431022142861658ff9a43e11327dfc46b2141374685a86ca9b9b0b2c694cdcd05f52fce0fa81148f6b492c0e347138a26399a0c0c2f708ee06020f5c2cb06021dc485c91ce836b01c45f980c30f6a08b40da87131ba234a4170812701fe07ac2924bf38cea19cc6944713836a1ed4116871317e619cc1708d210186049c17880ff01460b0c1b8858b1cdd2fce38980710f6a08b41658bf28e2706d43da822d01860b7c38986730ae63efc343471385be01c43da822d0186475469441b58f6a01c432382cb036a051468486a70e262ed20b5c16b0a4905160618144836b01c4165822d036a2fcc3538d21a1262ed25f9cd2917e62ecc60a81ab1a420c043b7909d0e96388c55e852506e2055c05281e2836b01c4165822d01860b7c0da86a706021dc485c844d19e22c3c7dfc2530bde17f40a18c6f824e03fc29282ef058609f428981b703ae05f20dac2df045a030c6948bf3182a3484180876f213a388c0da8abc8f6b31743da807118de080c68482e1116a37446938bb519e20a3456dc2cb15b537460618ff898df1ed403882cb18de0a3417f87712172080c92e8da898df349c3538d24916b15c47df47b580e237443da8c6f18e20b8435382cb06021dc485c9213116a11445b84dd19a4e349416582e10d4e0c043b890b9242646fc2288bb08f6b01c4061828d0f6a0c0c3b890b91ba2491c093925f1b51498e165844ca4bf385c06180a305ee162c2c7859f1a120b847df86872182027c9128f43010e24ba6e8cda90d4e424c5d947b5851a01c4061925f248e049c16f83030ee2084485c87b51a5215cc7df82cb1ba11ed670b82f708ee028c860858b0b1e1ed42cf8ff124c61a1c4a49224a4c72cf40ac8bf2a4bf01c4685925d8d4e3422924c5810c1a399a8dfc44d19d946c63098d0683bf077c5b84d33901e34ca7a9cf531a7d45f621c8449075944fe2928126a21f08bc1ea407180e2498a71cc1c70276096239cc593014518d634190c71a7506a621b91b080e3080c0384145a48e1ce2038c1a900e238e4166910f06021dc485c9267059a0c043b7909d00ea1dc485c9269059a0c043b78815045a0bbc2928157026a09f430685130d2a1a4c23084690b020454052805b1cb605f45d586350289443e87f8771217236a271cc7cb00e1375633c81b705852cde16f81490bee0952086d09d0e96043438246cf9fb649320efcbb12312297203ac46d21f501c693190ef00ea0b340384075a1fe1dc48518075014a0b7c0d4821103be476c12b8259055e04ec7e68c5d21fe1dd439d877121721dbc40a880b166e34ec1458159018a06620efd0ff0eea1cec3b890a30cf6375471c8f810276) (ReplayFast.packedGroup 6 0x48ea1eec2bb04620f7296ac2cb05fd4b4e4c88d43133128961d98a24812b025401340e7845e039a91ac4a72469275e6a189aa939b27346ef89d6816f003c00680b6a04b0b7c81252d18f3e0f8a967cc8b1a862dfa966d0b91a8535b66b68000a597138c19752c981ee4b1a38bc717021d4b1e23381cf021d44960428f71811a266275ec675045a449238dcebd1f6e3dc40c481950e353ede75e8197031a1c6a7b8ceb9031e3eca75ecebd1ee206140c8871a9d7b3f047db818b1d794b161dc83b313554b0e2e284e70c014b0616f8041215d4afe02d91f8a57b12cc25386008cb7146c32d52bb89b20b3485b52b9a1461eca95bca51051a297a95ad0ff237e29825e9c3b9076e2f4a959c3b716114ac612b85c5247b05f491e52858eda120a1fcc46307f149b66a190bb237d1de63bc91dca47f116c91f4049887e49b4024424d8bbe0932301c4e90c0508ee11d9285186108ee2ee823a9ec74a847b184c2850f0a1c57d8aed050a2c1a8fdc00f23f54abe007800d017146b623986a09d7742d475d84529fd30a4414a8ca89ee33fa40c38ed49ec7075c01180b69d273a4c0cb8f629ec33d847b881951d2508de11b82c28af315e42f88686a2df173411b4e71827a2c1a614c159051e39c4876423da35a08f4084467f9f2647b48b78b19100908ee2ed8c28837f0b3c0df8245047619fa956cf9323da1a1a955c22304990c7e16e831ea5530b1c1648b5ea54f0b3434148098a22202211fc1ab059e1cfa0e4c7450e7e08fc0e4445185c61142952d0c719ed1dee142877aa5470a4c2ee87fc849b0b4412690d0a543008400d80b68caf185432b407980f20e02945c40d19d1007e00f801901754a162ef8d18a4f349e4604928b17f549e6942928b24f14a166548289187d3d067a09284a53f0b1c948529d85960c0294dc223086142b616590bd215a4a4294cd0b921a1431e86890c723b14a5e85d90d0a52b10a41e647d38fa6156a18fc45b063d0936078824ca52702ec08a44318ce2184c218529185260bfa946c5710d094a2e142828d185d49e61498c6ca4ef0c4c18b8f5f1a9949ae22e926aa4df0a4c649526d8aa247da935c57724d317c434241eb85e207aa933c507098549968688ba4a4830a9c13e523f8be61a12915c6a524d947ee00680ba8e830bbc7e6423d848608f43a081c6a35b0b3c8d651d38b8a181c3204f7d8d5a49b20fcc2d91ef903860fc80e0a35b1c2c38887050e8e0a8411d81c68cff1dac33f5199807e137c0a9469188d21a428c4c32b1009461e09e8b9c9ec706447b1477ba4561dea8b5c541036144f60828fc904923e02883c5a30145434616880f1020943262ee81d0a137176c0e85079a0f246227c1c2491f053f6e02191989efb42e48518105048e3e02138c0f708d609c48b5810e9ee7136c3014f6f80fa0ea27b6c2cd23150a1e1438bfb052230fa143c28705163022126d0d104993da6010801301353d9e35387389a4f349c9428c709a4f3d0469386151a453d06309861b1a3d1a4e349876e8b2f3d0476980c51edd16562ca85969037184c40d4f659b7e1c627afc023002a02627a9c46d021d3b3617085ff08b61a32402c459100a0eb2764c18d1d993b0e26f918680e349e410580709d6f34b41d44e9d897212c43224e9b8a26191274cc52925153a563bc86969b5319e489e4d8588da34fc135810e995b19dc8834c15807e0962496c2e10bea48fa070c07701c11d462e290c90c011d0e84b91be8b8f095c0be85c70c011b4e1779240891b24b44978026867b20547a941cd85e21d420bec25309d2095a0a2c0890aae072a038c14502fa123403881cd05c21a9c74a82d5010a06ac19e82570442424c382867119591b3622e86cc839b01c4246814505c205f43438551039a3a52038c48d00e11b362b8868c8d27205469f448d828a0b840be86bf0d0e15445f38c15039b0b5404281ab2426474c0e64145a4de05120b0c16102be1b4a218c8150eae1a4c38242738356071a0a2c17d1d3a05146558bd116fa0b5c909808503561c443a38e38828b0b6c0a282eb0d66086408c91d11fb605f474e8257044208b45f38c5d22ba49a40ac8d85173a0b540d587050861051616d86cd04e604640a24431810a0cf616a87431c7105160be8e9d028a0b540d58257044208b421841459d3a0cf4116814484e71b3416d817d1d3a046412b8221045a499410c848d02b209cc16a81ab08633a646d48abf08621c2a74cc2d50ce21c148e74273976a297420b82728d9b3a7408c86cc80e301c45e84e959d3a01c45be417d82fa49e201ec385007905f608c817d182a2f9c74a8aaf0d560bac0d580a9239e3a5e84e874b0222079c23092769d2b30545f3821903560b5404292130e161c4484e874b0dea1d1c0e38e9514923f6c0f1818701993a56054807503c603340c38b3e88634274218807518e1305674e8b9c83bf08b460a417d843205f20e8c1d1242505165da81452136077a537c4310e1515768e981c6867b3a745d98bb523f605120bec11902fa0b6c8b2833c891b2b3c59f8a490aba484a19ec17d1d3a0cf417586b322ba3f6c8e88be718ba1234934433d818602f419e47599cde0b0a139c07504e61c6430d90b924d51c6e7618eb703263b22139c0750e321c6c85c875924d603dc139433d82fa3a747ed833d24ca49a4246817b0a12)))) (q (q (ReplayFast.packedGroup 6 0x1d6c211823915ee46a42f18e60805319dc33a80289b37436c91787f698ff16947234c378096059a5fcc03122751f9e33c8677062a4bc23eec5a51ac5000e0cf80028fab19dc33a85130c7d1efe28884050c7d1e362658361235d1d7626384c91cd6394c07c8e3e8e6b2fe461b8c03051231fa372c6790cee0c549334603807e074c262c0d722b50a6633c844f0582111421e8e2d1c320c5440441a58ca246340364003830606940018d451bc2381402684f50532384426286031bf61e1c3eb828102cd180e6a281a51c0a13140268679089e0b04222843d02660c4c27588091bfa45ec6a281a51c0a131427a81830cee19cc39a8e0d0dca050c0ea86031c12192c8cd473589ea132429046e596320ab433982bb0cc20fb495844c586c20d6c6fd8dfd0a224c9a14cc0031a8a37840268db7034a38140c182ad0576463c39b828104220a641a783611bf62c6419bd2f90e510a668e68d9c80d30e2c1904003834a060c0018337053237ac026806d0e6e0a042628e21006201a41af84f11c950d1e0068da7068e464a278c5bd1cc913160d28deb0cee19cc2758211163208e43ad864b0c9e39841f686008533000c32884f1066e060c1088299092a147c1b1836106b6131c31584c51c3a1b1e2de8e32898b131458c462b9bce378c6f280f91bdd0a6632887cf0faa1f5c85390fd050201b46da804b04ce0a640b382391632378a2d3cdf10b4e37da262c2390eb5126602686c6866f06946a98d411a72060c8c790a70f9e015432884f50fce147c1a784cb099235246ad83ed0e51000e0d282bb056a09e40c186770cea000c19b80291ab90cde33b8675066e37d4014c51100510cde02681550a22398c6e387070e6e0a040b38e2d0c560d3c39483ed0dc9059e1b0849882ab013418a86790cee19d4099932709861314274815502ce00a46e38e7b0ca60cda0b3c6770cea059a0aac6770cea05540b3c0291cc5055633b867506c238b4014c4050c91000e0d282bb056a09e40c186770cea00a4993800326664cc49918649264a0fc40aa802d86b60d8470c40038eba19dc33a87350006354c6a08d5d1a92098c32084cb0c96059a001c735000600b239ac6770cea36f46e38dbb1b724c94324864107e2192c1a0919522d1000e13180030f7e1c1c71b40038cee19d439a873706920a04001806907e200c43248e2c805b19dc33a8deb1bca37d46f18641099600c432587dc80531d740d282bb056a09e40c1867509da00a46f58d411bca37d41ad802d0dbe0a0489687d7068244341f88df30cc2190a016c35b00d200b46cd40298eba06940c180290a16398c6ae8dc71c820d6c3838737050218ae034802d1b6100a6276875d034a0aec15a8279030619d428b802904c634e46de8dbb06b618ac321917b267118ae6dd835b094e13b433b867307e218ac1a087890f1a43743eb910d1b8a18041f683df1b72132c8d7402989da06940c186990e6e1e3401483f1247236ec8c98da0a473060c1a0815506b636f48c98da682ab060c69c91931a6d00a633a864300524caa021c4c70a3d00a633a86430c96060c2768699214e1f3c39b82810e6a43f425381a5042200a40aa8d5322d20d5c28f8d491a9e131c02192391aad05560c1835b05324c8c11c8b188053060c24a8d53053201a411c802902a94ce669c8dbd06b644346e4865d1b894cde72393359c660d546b153339aba39041aa8e2ca66335046f283551bc54cbe33b86750a0a199432046e59b621b9473d532d9c2e1944740532b8cc6391a994c6631cc94c9e33c867702660c4c27584c2a64b13cc27a8de4a64738dc71083551aa545a6265835322d1148e27a8522a64314fc0e2855a82cb13d40b2531f8eee1db423f531d851a0bea8c2c031032e13cc8c287869f773eec0c581851d814c6e0e9914aa28b14048a251fd88d247f487f5297854a0a9c3fb82789fd74a5c17d4ec7830a3b1a7dccfb91d7e3b5c0c28eca9f733fac0c8818b1f713fae7e181871fd51eb61e780f10f594c6606f80db07514c5e16e8686a15f0b7c0a190aea62b11ec86a8f80a6270b343f885c70f721f0c85186dd18de193c17f468d8bea1a32988c57126114c3e2b886a70d094c3616e86bf11690c7e35d831ea617141c1a253098d6e48fa983c2c705261de2982c567238d1eb68ec85e30f593d8616881049d273a4c7b052e38dba0c0a1b5c19506d5380e16592e28af30b8c2bc45378372380a297c52f0a6d4c0e16b8680a6030b5408352ff88ca119c52552fd854a09f2971c2d525c5170609a85c0a5bf137496f52fb86d210aa97cc3ed04ad4bde054829ca5eb119423389a2939b27344c952f3802e003404c47178e2e1202978c51509854bbe02083329da33b3c1a98ed0a02340241aa9010a5834b0419852ed85aa0412346c2e10d194bae23287f122a21eda974c4650d294b9e2329118a5cb1ad418151f580b647d2971c2d917014b6e9718a2525b64602971ca19143a488c4f952e18e52074c1d452df80820cd2940c4650901460651383b314390f66273918081cf0f6407351f5a50247d2962c6db1a854ace96292b313514b7659c832f09ce096296dc3b3244627d296cc4db09be0952512ca2514314b5e26e8334994b184c30d8ca4a583010c960462585c2489434645c788ca1892117c22f0b8d0f7622e83a4845f08bc1ee523b8956) (q (ReplayFast.packedGroup 6 0x14843e890dd227600dc6ba406580ae00ac01686770ce6019472784e50682392c27990b107be0f8472986010cce3962032c057005616b40168003083e149c2db806509e20f84586887f0eb605f472e475b800619e433b8133015e13946bc87098a56130a032c003070e2c6c1f080651cc116de2798d5100ae00ac20f85270a320ce4016800309e20f841bb8b0c8a4f19dc33984e90c02192c33386691cca35547398003015e360a20fc057005616b4016843d08960fbc2db8003005a1c242938b2d083e2c2a384c40b1615149e0018527165219d43088b308a4f13a433c86730a4e1b1e0ea857e8a4f19d472e8527002116de1ef84f3216113f6279878689e3000c73580af1afd01a63398b0d162a176c589866b1cb100de01b8068868316ac72c425d8b56360a0bec4df0006054e6f48d7c80cb383400188770cf219dc15a82bb0266137c26185090a0a09ec6f98e7b04ca2bca02bc0570056368c0be85ad005a000c21e844b07de13a40a980651b4d05f60018385070e36ac0578d6682a719a433a8b0916422c942058b1d0a4e18446d8406589e601946a88d6680cb000c6f44057805616b46d180570cee19cc03286010cce36ca032c02b1b460ce401680030cf219dc1568673057604cc6d7825709e2054c00a803f098634dc1bb8d67248a140c6d6405780060ab421e86730576112c27284e902fa36ac6d783ef070a2c6c59185e315cd00ae02b84fd005a16f40328d631c2e13cc88687cf225a00aa032c5bd0b7649fa015c02b1c65015e12e85bb1cc64ca412e85bb1cc6388427e86770cea16dc25384e50c7e39741f88dbd1aa6015c2d48e5e80af00c402b84d5005a13e41a087890f1e4374373832100ca0e0c1c580c31af2187e0e9809e8b6f09742dd8e6309fa381471085d1000619e433b82ad087a0aec225813304ae0fbc6d38153048e0f8400a8aeb0986354c289818b1bd513f612e85bb09fa38147308e630b6e187c6f5818b1aa5187e33984e90cee187a2dbc4fd0b76398433984e904ba398c33085b71cba000c710844f087a37a46bc83ad07162c8459186551f5e3e022dbc5b11cc913f62db84fd0fa21f3c3eb90dd225a0a043638e2b1ab600ae279802a8d8f097401686c70e12367c6a4804f23991c26274802d0cee19cc384860107be0c8c3c6803b1a6d1c2633386611d0113f6279802d09fa1484363c4e909e6097401686770ce618ac7088dfb1b3a198401d860107be0c8c3be912d0d8e1f546db83f100ae0d02363cde1031e3512315c197031a350427486770ce6357430fc6610c0210343ea44fd805a383429081971ab513c658a8b0d0bc62b9212ec25d0b7613c212ec6c709fa187c0cb825c8c3f16f470b44fd89fa00b43c387cf225a1f046db802d0b7a358c02791848bcf364c7128053099645222dbc4cb098e1fba250c1d31b0503e615d825680db062c036402d869e00b407c8b390942179c2db93348bcf179c1ac83551c39179e6a783511a9112861a780f9167212840168d4b1c320d7c71a83378b6e391a07cc02d09420d3c07c8729066e16b6001844f087a0e9c05783a481f300b400182ad057603e48cc92f9005a000c07c80af0942113c21e83a5066f16dc99b40f98006113c21e80f91a5a0e9c2d683ac81f3113c21e85750b760eaa016c02d09420d3c00182ad05764c8c19b8fda805b12841a78003005a3f6c39480f9005b00b46a583531a9113ae89a8d4f06b638d2250c4a10eb61c241a783630eba0a640218197031e13ac8748de289d704cc27587e71bc10a66058872900063f6c07cc2ad05764be2058c64b0cee19d405887bf1c5902c63288dfa80870c5419c80030cf2113c1608445087a04cc14c8d2d09d63f6c9938b390e5206f43f38809047213b4286838307be010c0588e7707da39d42e185e70fd6429c8c78dc281634c9c276851f16720e0c0018d2d037a1f443e78763214e46f400180f90162393a07cc445062a04cc21e8679089e0b04275880901f200448c78dc0808718ac6f8853f0fa6010a14cc0031c3a0a647158afd1bc6436c02f87f704be1d841f884051c4e38b42778af70b86187a57ec4f5009a2bdc3e790a70d32097c0148db904da38b257bc0430fdd0a6618a8339000619e422782c1088a0ad421e82bb026613a43f38809053209ec6fd8de304ca2bf43338e328ebb1c2419c834f098e1d7470e87ef9c4a16c4719475d8e520fb43ae44a18e121b941a780031aa635246968b390942131c2ba8d5689431c246a48445062a04cc21e8679089e0b0427588091aba0d3c39483df16720e0c0018fdb047234b40de86e51aa62bfc25084a307da356c32685e70fde1f7c2ad8af695ff04cc3848d4909d61f9c6a093270a1a35642228315087a19e422782c1101235743728d53025a0d3c39483df264e13b40018fdb04720fb46ad864d0b86179c3f587c50a7e2bde0588d568e131d6c1b0835d04ba353a252c18d1a8909762de8d6282d313a427284a709960c2c15a82bb04ba4694023805f1a7235046ab8d5b1a6a13d42d48d590a7e07840b48d5d04f200a20b4c12d0b8609b4252870902d11d6e372875b1aa51b9609984df0dc91d6e1a783479c0a000c33b82b50ce619d415d8dbd1b3637ac13c818b04c62c040148e6309fe0d1c3ad864b0c9e18447308af909d21034300475b831619cc0018aff15fa) (ReplayFast.packedGroup 6 0xc07c8fda805b00ac20a840d0e5100ae015802d00be14543f490e8805b00fc01586e5007600dc01680431c4237ac01884d1070a013419087850dce015c033818b1c09015e01586e5007600dc1d885ad0192032c6c786031af1010e01f803b006e0ec42d6802d000619e433a84c70086378c27a818f009a35a403287cf03b6429c34c8057071235bc6f48603094e36246a385991c4d015e12f802b006e0ec42d6802d000619d45848b25005202c47168b210c36104c58e4043806e00fc01d802d17f243743e88d690086065c6f04043805a00ec01f803717f243743e88d690f0e13bc2d3403f80561b9418a803b006e0ec42d6802d0cf219dc099804302a6389472e8031070e35f401f8e690a1a130c2748e6b00ae37bc0c7804d0c06364c06480670dc243743808daa80af054c015803f1cd2000c06e403f82a6389401b802b00ae37bc02f800321b614546c58043070e35f401f81d3029a439c20291a680af054c01b80431c4a0e1c6be802b0dca397401d8031076216b4016818f0dd2180c6c94043806e0ec42d6810100561b9401b83b10b5a02bc01d8031006e449c3c286e702a6010c02b803a808700ec01b83b10b5a065c0348e08805700dc1d885ad0056010c0348e3a808700ac70c80431c6e00dc1d8803b06ee16b40168003070a2c240cb8dfc808700ec0158e19006200dc01680431c7613441c283210f021f7c0b281bd237a055471e41658056386401b80431c760e1401d8031005a1344190877d214e137c00186790cee04cc8d18015098614142848e411bca01b46fe41558b42391a021c02b0dca16ac723403b807600ac021403b8056352c01b83b10b5a00ec0348d5682a700dc1d88152820301a471240af80d2397201dc03b062a00b400186790cee04cc6a98d591a92143426184e91ab602bc080911b0fa243743808d368203354c27a8d4101bb017c40140af8ca6351201dc037005a000c6a98d4909de00ec6988d511fae1e043ce817d1a6a12946a081f11b1500ee01b8d49070a16041d885ad005a000c15f82b51bd2180c25384e91a6a356c65a803b21ce017c6a081fd17b900ee20284131aba193466e4037805600dc01d8d5300871b946a5403b806e00ec01580431c6e00ac19b4043806e00ec372836d068d00de01b803b00861f746ac4043806e00ec021802b18fe38f2032c18f009a0592021c0370076019426385a906da14640168003056a0aec70581970086366c13c8dc31be22bc41338154808714542888df1093239da01bc03b02d213bc03284c7005a000c33980af04ba43741b680dd032e2c542de8043006200dc080855709422b22021c2990085037603284c7005a37ec0188037020203746b5425d89de131c01687d10a4235a40cb8de106da43a2057c065098e00b46a280af0fa2148428e86530ca218ac6ad40af9a920194263802d0006437401b8d31015e37a20b4c065005638646a5803109de131c0168dfd032e1e1c3e890dd006e04046b880dd8706037430f40af86da05a2032c5b50b7a39ca02bcc371b8100ee0158e350dca392c70080af00ae394c01d8e1d005a12543e890dd0e02368a02bc02b1c6a1b9472583151c3a19e422786770582111421e813309d21f9c40484c309da39546f384cb1c0206340d28d4e8077194c700402b805600ec03280571c963804057c1971a9d015e01580650682137c0328057005616b401680030cf219dc0998e4f015e394427c853f04ba130c28285091caa379c191931b1ae90c8e09684d1061a19d41c580370efa44b43e291450b86183c30b8e530cd233ca12ec0650056393c02b84df0b5a000c6f48d7507162492057c0650056168472c406580ca168c0328057015e0e1401d802b0b5a19e433a806904ba39746f7818f1aad09760f9850f0b310196032803b04ba16e473c425d9ab2397c0cb8e0a80cb019401581538b5a01a2057c02b0b5a0ce4016825c80cb00ac2d68057067201940168003015e129c6f4832300ae00ac2d68339005a054a057c057005616b419c802d015e054e1c2825c815f015c01585ad067200b472e80af09d239ac0a983239afa0e1c12ec3771969054e27c802b0b5a00b401f81d3098a179c3298e08815f000c33c8677026637a42618d7d070e2492032c4df005a000c33c867702660c8c1c2838702a6000c057825c80af015c71080651c4a16ac719406580ae388426f802b1c3a16b401680030cf219dc0998065064732d4492870882fb0e2406383bc80d319e4339806880af00ec6fd81971a91014e02990aa807700ac01d85ad0cf219cc02b8e2500d313943634057805600ec70e85ad005a000c3398057162a2c242ab83891592074c6b7405780ae00ac19c837680af00b4001813309be015c5854065871237a46b740578cf219dc295887b098500ee01585ad005a000c33c8677026601940be84df00760e1458488770e1100ee0be84df00ca134402b803b005600b4001813300d2107c1ef83230f0a1b9c1d18d4e883f19dc33986690c0101a633c8677087a112c1f78e5300d20f8443f870882fb019402b803b005616b40168003087a112c0be84e907de107c27984f11ca60f8485844f1a276433427e441f9c9639841c283e1163505f60328057007600ac0168003083e37a40be441f80ca00ac2d68339005a000c725838506ee2c220bec4d109e6))) (q (q (ReplayFast.packedGroup 6 0x25242c08411084a123c16583b5089a2454385846922a1123e021890a81bb115406e448d892235cc6ba848b090a42d2244c9250766244222ac4550b024baa243c3b7124911560aa895a887b3ba421e8ef2889f113c22a907f0c9e408a22ac64d0ca640b2227d02b2112194483e443d86a63c1a20fc3e11f211066355845081bb03744a443e7a41a482a1e4c2e123c10ef690b8d42875b00ec4c643a788ca119c4374237859a447a0ddc1bb046d0e2e18a8313071648441a983a386b63b7a1c5c315062640bc032904c870f1e643de43478d6a0bfa0aac38702aa0b2c18087770eda0d1a1b6c28d06050d1e1a3838b08fd0d1e08b83a286830bdc901415586da0d1c42283a702aa0eb4434838b095a0054109815110f6082c10988af112a02a40d58eab06821bac492871d00c21d3c48881e30786061c19f43ad8ebe055608c8154874f086447b415582aa0e8e00e802308ee0bdc7b392928717119c4344347868e23dc9868387807625521b6c11f11ed0d1e49288f7076e047c4224341822202a4457433985c615cc343433785c64312193d0d122420f9a138c27120223b52192c07d06470eb42da83a6864318348e242c18d7e15cc8fb42b98d7e1ec214cc22d1a4109c6768835b06c24012057c2230512185413840a1807624cc25d84ad002a0c4c01180a10afe22840468d431e8e3d5485c8385015d0976485808d111908be2d480a283df1ee485191d883430a44181417d85160bea0b2c3b70901055601d890480d3119c38b403f88aa48a201dc03f0076010e0218315062e0c6406e8493090a122c1a88e431c8e114a021c313092612142458e331c5e42d201dc03f062a05f401d835f06a20d7477985b91dd900ee0be8069008600ec4a4406586c24a0a01dc1830626120c3dc90b9214601940b28f591a763e048eb803300fa13542a883a90076249c3c281ef027e0cfc0aa88bd0286223c909821b107d05562ee815482fb0c4c021817d20820c54817803f1dbe0d6c2dc903882fb00fc18a831302fa068481881d386c63b720d0c315062605f42dc903682fb00fc18983591dd200fc1ab835906263b8401f804306b216ac0be807d1a7642e43dc8949077211fc2338869022e21120bec3131dc60ea47458389124901a6021803f00d20d3c25a84ad062a0c4c0be8edf1dfe3bac1a981a082fb0d3c25a84ad062a074c1a8835d1de605f477641d3869e12d4256831506263ba476e835702fa3b82034c043007e0d3c25a84ad062a0c4c0e980690f72120c1af835906c640dc0be903080d300fc16c83132172428c0348d3b23ae01f42a883a910ee018441f8117023e218c30588ee83a7010c01f82d90626220c030884d023e23fc18087712172428c69d91d70aa201a403e83a9125d01a601f834f096a12b418a831300d20594820902f06b60686908817d8cd614f20b4c22d05be47220aac4231261040609781310e7d010e06f83b11292120c3dc87c30dba42e4422921321fe225410988f6807f00fc4a4804301bb124424984850916395c72c90b4807f010c48880dd02aa040401f83130f7242e485180651a763e048eb807d0ba21544402893a82ab00fc0aa87b902cb42e48518d3b0716475a0aac04301ba2442080c043090600fc48887b900ca0552058c0871f3500fe01f8429122100fe02180b1007e34ec85c80af8f72120a01fc07d007e010c488867b095a0c5c25f83130202253c492911d0c0202bc49d4101811a021c4228215112900fe4888101079200fa080c0430162244469d90b90f7203762408463082a250201fc84500fa03742d88087008602c4080803f08b2253c24182d90f72428c82e893a807f010c01f80b10202244433d842108bd040618b8313075a24c40808153a50a2042080c2d906260c647c0905d0ba20fbc49340dd81be0c4c02180b112220dd424190470f72428c7c080dd0ca6403206ec3c310a200541898023013624c40438f468163010c01f8948815f176c81e403f862600fc249904080872444058842505b202bc21481010762010c4bf90eb01b9040603480af01ba1084212896281bb02bc20a867b095a12fc1ef860101ba10944bf40f98e1e1e841f240dd8ff61ee418985db209638ac714849301f102be06e80690f72105405740dd82021ee43fd8153015e104c06e410187620c4c85c90a31a76475c03e85510752055416c905d085224c2058c91100ce0ec408080b10086054c3dc90a323ae0c4c85c8d3b00fa15441d481558842249a0a9c0af081624ea058c3b1083202c4493404392c624bc22c80428203019c48880650f721fec21480dd87be19ec25684bf0c02253c21283b105b20c4c82e88110db634ec03e80dd008644ac21e841501f3176c86383b1062a007400a8313015e23244b683770a32195430686110c2a09644c188e503420bc488040af815e11fa06ec025003a0054011848d0efe105449540b188aa010a057c463128101a616c90b92146498469d4067870e0e1431a4065a172428c7ac83e11f01015e33a8471216900fe2478489007d010e18b831324520e9c2a8807d0c6900fe1898e2f1c66121c85a403b87c20c9201bc04b005e48da018c06f018a1bba016c5ff237500ae48f87b8800700c4214802b006200b40018fdb089e0b041568445087a19cc01b8327045d00de01582b900630ab4015872907da) (ReplayFast.packedGroup 6 0x9246ce403999aa30648638cc8806f2a7453b90c7153100be0018dd31c0a00a415a82bb1aa6064401b81a71bd600f401c802f1cc609ec1328af4805f37ac0018dd3005e38140c88677056a19d415d85111b7a09e413186410c9619743928e60807b00a401b8deb0006069c7028dd31aa6064415a82bb1b7a09e48434037802a000c6e98d53005e38140c886790cee04d46de804b00c600dc37086df21ba43d489685bd09ae392c730803d0fce130c71b84ed228d00f60018dd309ce1384710803d1cb9018e6a9803900c638841af806a80c704d43f38e051b7a012c0018dd3005e064415a82bb09ce398426b872b0502018c2de8e4b0192363c1b781f1050500e62de803880d716f4725405f81963f4a02dc23f0ee1011e00184cd0992375a01cc4eb1c96354c1ac8e368053358c02d805f008e399401c802900060dac6ee4039800637740238e6500b6017c6b1803921d20dac7234039808e3a047328e17000637746b18df700da1cc487a80391b65011e02d8047265e3a02023c01500b6011c70b80031bba358c0c8802f0cf20aec225806b0cd239f426b8723214e01b46fb81350a1214bc0bf406b9c2e123c02d805f00060ab415d848d04aa2ff41338dc880bf385c325805f09123a04327848d1cf9017e3258e17000619dc15686730cea0aec7328653265a39f432084a70909016e24a805b1c8e1fdc15a82bb245d016e00a8495026a19e433b805b1cca142426181a300d5016e70b80031bba358c0c8802f06b613346e480370dc243d41218140808f0ad415d804704f2011c70b80031bba358c0c8802f0cf219dc22282b500b605b402f817702e6365c08a8e4703ae01ac732835b09e62b6452180a9227101ae70b80031bba358c0c882ad0576136c26e92d91cfa4cd41228ae4808f385c0018ddd1ac6064433c8677088a112c023805f1c8e37240358e81080e099c1fb8af9189205c499a835b03ae1374732406b80be391c6b180031bba19dc33a85130c821994325836b1cc9011e0238e8100d600a60148e4680d737dc70b80031bba358c0c8850100d61cdc24c406b9bee14040238e811c2e000c6ee8d63032200bc3c1806b1cfa135c39190a7093346e46e4406b8ce619d43308751234212241ef8e330f1a3992023ce17000637746b18191005e37dc023806b0e6243d426b8e7d0e6e0a0413282bf056a372401b80630932391c02e8d97019239642d48e7903fa07845e14499a3424cd224ac2b5057609e2246c0030cee0ab433982bb0919123e0018ddd0cee19cc11c82451cfa19a47b9448d84a63dca244c6770cea49ea242c25322c1090e0018ddd048636ca1d6c06f0ddd072e40b833e812b04f40e54091802a024404a43a7991233c460d8ce9260e33b21c5c46301b9010e3bb876d0efd005600a80430715008e14b8302802b005416580431292008c1d3911e80871094021891081bb0b2c88f4023822e046c1d6802301ba252400a84558fe21f0c18cc6dd253903764bd894901ba0c5686b877e80470eb408d8949022e0c5418c8475080e183401187b70f72205485c92e901bb252400a82cb01ba041a1d6c11b07150c5e3d08796802b005447b4023804611fa189c6b711690556232823681bb01f418b831302aa0eb46a680dc877b4b943f8438b82aa25221a9c62f24010aae166860a84bb11c434d421785e21a82104c2e723890056109801480af11940b2403b8d563ed2012c6bb09f5005608f8119002a0ec40918949004a209401d846710ae20b493b83bd107d00960128056813b36fc3dc4057823221a2012c119002a0ec40918949004a055402b4025802a0ec4091894908ce12043dc90b90f6e427408f807504160092047d2ff2431015e453886f08ce486201fc19703263b02012c8312426221a00ec4672439005608f81231292055418980151ebe008c1d48551261a007400a930d0076228200ed21d0039008e232895a803b20b41558856802b048c4a480570912015c18a8313007e0054827903b043a11541aa8ef6802b16bc02b8025003a0054011820904320874105808f013a170419f838b10e6097424a4209807e015c18a8313209e40ec832835308aa0c54827831320760d4c2568025003a00540118209042e17040a88fcb10e51156485888d002a008c04e8f4d107900fe01f8551090a115435f85be88ab121402b838b08a912162a88057096a12b410c85b90a7a1214243c669262d121600a84ad0432054419f801d090e123a050c4652439015e08f820b01421afc24281190046007405d80571ef502860918949062a0c4c1bb85b90141121e10585b90da23bfc0c38ffc890b048c4a4821d090e211222ac90b111a155c48d42ab85ae074e36b8682824b0d5c0e9405790d222bc0548844807f015c22a8949078a167c01f40578556049402b8498824b1154248894880af0aac02b8455129212ec25680150626008c2458485024a026c109857f1ada42d4246808d010e20b2246c313091a35f41c28d6e80af23dc2508056855711544a484850916124c33990b50556167c86f44a188aa04844a44499807624ca24acf3f03123d2a247c877110a155c43840dd926a021c42e405781ba11544a4804300ae109448e405788aa25240218023002a026c00e85930d6202ec2458057084a357c41e40dd88aa252406e848f0086109441e448f88aa)) (q (ReplayFast.packedGroup 6 0x7fc42044d586120c1418384d48b3342742524595903e47722c9d00b20420d7480c41dd83ba21022c6c6b9224515b62d783a88733188c11a827c87230ccc19a839907220fa4229456981c6099c07e413f8712134c09f87272641000e33b800289a31194885406586ba019221fc6a709a104e609c843e898f0bd4263402d85c200b215ec2b1057909862b48e4883930b3c0e441bf838a06fa11ec2d5047905860f08260825b04b40b045238ce63742140c2ed0501147696592c083ab075497042bf858e1dea15ec2bf05790dbe356836e80a711cc256869e807711cc16e82eb0d56014c01d44fd8d4e22d226bc2eb0d5e480a1a3c34708fd04de09b81390cea0bac161441985964b9a174c2cb048303c43864205915a02a443241dd8482030c33981dd05c608148608213248d081618282e905de0812107c2cb0e190816102820f03ba0b8c0618137026615cc0ec821109ae1adc03e84fd0832147227ec9070a46497220cc8210dba23cc43c86ff11ad083e0ee82e3018619cc27e82eb08321aac10790c11ed201246c0808710e913f60ee82e309fa0ba20eec0c30026008404c81dc8a3b235c8f3894a89d7119490c4205848225120eec1dd03fe23ca0eec67305ba0c1418490c100920774102887883bb0c14184867305ba430406181dd2542357a24cc6a70b461a82174c24121dd0926168844c8483048c47981ff0d7a1144850892083ff424c44841dd81fe19cc17441b188c608da0aec13502661c6a081c2d902f901be08e82cb00de13ac0ae88c7119a232c637881110264c4c3b686dd119e1dfc23f931d1186119c45c810310bd057603784eb095e1304304856d0526057414982cb231625a20aec0f11f0d01be25784c10c120b2c09a858d00de25a446690d121721dc43dc877f12e60bfc142878b11d101be03782cb06021ddc3b6877f082e230a094c2cb0c1501be863813500de07e414287b911b61e2c3bf895c80df431c0ae887d059606c417d90c7104619bc1658135025204e43b787712172428c8478d3b18de475c07680e90bc2175c120806f022e149442488db242601fc44b87050a8207fc0b088b082bb0a440d884990522431c411866f059604d40948139026603b407482491f8a0904181876f0ee242e48518d3b23ae01bc08b85251092236c909807f0e0a15040ae406fa13a208c094886b08ce1474088870500aa077403781c322d5092614882491ed906c609a81331f663e0c7f6415d82b205740d8458d823a260446390c712c115b64c288cb218e259208ec411023906b60d68aca823b047408d851f024215b443288ad1082388c49e456d8596478a297c13902664702293c66104b114861e78326823b109c08e425b85be094a08ec4b7098218fc08e813504fd04761658139026614844c5897711d6261c291836d23161dbc3b885d10bba427485c88cf1bbe21b412d82df1146484c08e88588a43149c96a876f102a14848ee893c8a4f149c4c2896f11ce186c8fe4527851a23a446f861123f9148e475828d130d14864b7880b11cd147e2388c4c8a3b119c84f450fa1aa1dfa27ec0ff09f9040e17781350272040a280c45d261d13f633a82f7218113e63b791be89eb0bfc400865889e71a4c96a44f1827204cc12944eb89d6261446685df12d113ae27588bf0bb6232a275c5dd0bc62592174c2e905ba4302274c2850605137e85190b905a607e489e44db826a04e493a44d78026008404c84511ed1135670b90c089a3158426886a1086e110c86f82a90a9d134615282b121be10ec2a744cb86d6442224ac6370929132614292aa898f164c35144c580e2285a04dc017001a026a219c38d08660f92261d1e321f512fe0dc930489770ee424144b58dee0342029c0530d3d12b631b8631008d129623390fa89430b346fc44998596176496a449588e61a6a193c0f1064d10fe28285cd008d0eee3448437087e1a7c86082b482cf0d5c1dd879b21550136265804d031e059c8e18522891f12c411684b3094e0a02246c2591a5a2012029c50b21be150c029448980ba43ca242c3a916320cfa15dcf590d9234ea001c2bb0ce60ab400182530c11112e3228ebd0c7d005600a9024888b005431243c1802a16521d7c015233d0e6e00a9152857b005415e436f802a0e6a1b5c0151c990ad600a83ae850700548ef4281802a364213cc0150b19095600a862c8487005491341d7802a15b20e9c0152449069600a914e82e300548a1406b802a17b2031c0150d15014e00a86ca808f00542614027802a009a01ec4730c4e1a6a017c3570782014a014c029005e198c0b8402f807a00bc01481d30b7a011c6f383631a81011e0b88667008e192c03584f50a3e1f3c85380631c221c1c6e3406380d6463c6db84f5008e000c15d82ad04aa01ac28c81a5034e018c6ad82451a79074e017803d00d6146401480030ce619d40d38b15162e074c588815506122c0a0e9c4930051063623281d282ef48544d4403d80060aec156825302ee00a43398675031a00f460b8c1909260c24609815518050636333817082ef00a401790e90b7a13aa0b8c4930612191a036c7af04fa05e2035c00300da01ac6e7406d8006064c0c68dca80d7064c0c48de080c735740018d3d1a8a0ad415d8d4104f60614571402f805e16e4014403d800600f46e78dd7048e366201ed133048a) (ReplayFast.packedGroup 6 0x192c305895f21a2231426585f509f60b8422e82590a860eec0a484c4853f1dbc002849506220c3c337876708c6175a100c463127d002608c800590ce001424a85b1000f19bc4a94005801210340028007000a125423380090d4e125423f87c30dba1ee43cf860b06160c44484896b07ca0f8c46885d105c246ec476836d082e2622003c60b0d562562002c00907e21254233830d0b6211fc26085ad053e39143dc8e7f053a4b1c1b490b90e52041c0828ddb000e001470a8d610ad2064406286e3246506d61718451065e4b2c27386868163139c1974009801212542d8829f08ce02c430584231312176488f8900801312542d8829f08ce11fc3dc90b9020a1e7c3db87a5016219ec30584a30622127418681b507f60fe4306861d0fe61bec3f6800921a225ac4b388dd0d4a1304722827f06d243a2004c4a3061600240028311093603cc2f283e2836b182c24a830d12f217844b886a5125a13ec2608e4506d20e7a058c49508ce0c2c18882010b6211fc14f87b90f861e7c36e80b10a46169c2f088fd12be4c741f181b511c1169e24a85b1053e119c23f87b90f861b743cf87b70f4a0c4418683fb07f218342d388f911ba4a4417891c51181169e24a830b0622169c2ef83e311aa22ec0dac5d10369148e24a860b121216a44bc40b1892a119c32582010b6202c423f87b70f4a182c188830d0d5625e41fd83f90c1a148a058c49501620c3426092fb1c89148e305896b11da177c10488d08403125423382010c1e23f42e085228c1f080424a846707f616c414f860f223e2352307c201092a119c1fd85b1053e1dfc3e186dd0c1e0c3418887b70f4a0fe4306830d04fe10843fb86a71c89183e305890911da4a4401688d08403183c24a84670c1616c490e85d9114a0a740548201116d183e24a860b0b62176408f885a8bb3116c18586ab0bb20fb4718460b892a0c44187867108ca45b2304c52903b9180e22d806b0d09131626289288bdb439c02e83708bcf18a40e68441046a45cc8b8858f0b1607749348046846b08d470d45e192be0f9446245cf8ce624b427d82e10bea10e421b856b0ac20eec13c82af0b9e1a6c2c781dc87cb4344078870f0f420f922efc311064d176616e86ab0d1115161659252850319d43508137054a0a04229854521bd09361118289049910fe2c5843e8baf1ab417b9203127d0f96185831107c9125605889468817163c24a43d188e60f4417b8e67022a101c20587fe8b830a3414988e1005a23122dbd0b70f6516c6188830f08ce45b22d6c4051c8916ae17b8fcc8b5325ac2d3c46306160c4423f838d0a461ee432792d08a470c44187847f068e1edc14f87668a1f143c85e44c186160c441878e3122d90e36188830d07f243643bf40b1824602c218bc38d062e0f92058c0b111e90d961be80468163109448780b10236219a058c121108602c41b2895309261144849889286cb148c25e893906ca1302058c0b1124514be2f482048a47109c4a64435808242a21b2c2cd0cde0c2c188830d061e11ac21a87690ece1d4c3c8870b0e320d9469d80c5022113c635884d5868a4204297433186620cbc00691a4816313c4889867b02421354058926d10551356212883b21261352278c41d084e109409084f10b4e02c429145a7922e213c058c3b5016114be2c7825c8a47246425e891289e3213c42584bd10a9136e19792cb09ce1a1226ac4251232444c44544cb92f223144968970864f177c19340b186160c3c0589262898b350c44c443586220c3c21a87210e2a044406381068983102449f44bd86160c442ed913109b10fee188830d01ee0fec3d487211bbd12de3a090e2895f0ad408a44ad80e228ea247d0231e0e062c8004447888e411c1aa905a888f0d841ad903680af015c222d0d7049108ee11d8c2f1a2e178c69243e785924b9a01dc4c51825004e009803a80a7004c02943c18026132a1d7c01309590dbe009848e8123004c048436b80261112183c0131d750bd600983c0856b004c1d742b380260dba141c01306d50a06009852284f3004c15a425580260a0a121c01305010816009827883ff004c12a41dd8026090a0ebc01303ad074e00981d2837f004c3e3406b802601aa031c01300c5011e0098046804f004c013405580aa46aa0b0c2f505e205ea099c45d2519004e009821b026621e20aec5b9220d04d690381351ffe061c7804135832a06247654133826616e40ae4133826604d401041378566111c350411d811a48246a140999e8640741c4902680df482c1f3906d06c23bfa010cfbb1fe23f240c38eda80370b5c3d985572105004e420801b0026080c0ff401b8026082c47940138026084c479806f0026084c0ee811d024e006c010923080df255c009806f042623ca037c1dd12a2077408e90ff0eee1db43b890a303ba004c4208f810ba214bc0378421121a25141dc92808027077425e84b7095e04d426085a71ec616a41848305060e16ac1028853105220bc33782d7002604dc26a90c110b237dc0b084db106d004e3378829002604cc0108dd91c2602646c084f1037e20ca102c5a7098212bc25e84b71ec616a41848305060e08142d5cd951b2e43022d4c5a703ba130425784bd096e3d8c0098021024e026408e88611072222445580a924260214793870b0d62427403a89068b4f169c08c88f28b4f))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec0da83cd0bca407201cc417021606f41f884790c0a00e42b786550cee1b0c32990751f6211941e683830aea3e54789908501c6012c07d87030ec64c5424b467787e216ac30f86b90cee07c40c046778cee08be2de822e8cef3ea477d8f8f20a240647fd8061248500e620b84830f7242e43e186dd0d8a19dc3a080a50072120c3e186dd0422106425a806121fe2d0a362c6770d7318ec31246b58d6e11420fcc1f90f710d0635683408d47403c769835b06aa405c7cb90068c3f101430f4039883200e234cc33521191a4e0438c8a8cf327f41b68a3c8cb3434451a462b883218ac32c8679090611fc1db842d064e33ca345c2491ec203c464346798f7242e431590d10cb119de33b90ff21a230d41b68bfe8cef43fc68e836d18d119762b993088cb3428460e465598f6300c8638c808ca7328460790c7196519461db8a948c83431c51e462fa1a22782316d075203a3ff483b8f910f923bfa315cce72142328203dc07b0126009a12ac255008e05246c346259136399a30fce670ffe0dc22a4c54900f118762528bce8b37058c880456f8ade302c65785e3193915be64f8c0d0bb6301a2b2c2f70aca15bc1d780530b36399a307d29f145d182e5078a41147e136451c41558042055203dc07b004d05564d989a702aa26c22d4c5a9091d0f5e91e92b107ae101a00ac22d0c7a005225ac4b509050e8e9088065074640ba257c3b91989111e1db8ce0887b0bcc25741a5888e10f2062ceff1ef603147a8407b834a01ea2f6c3b9076e32d22f2ceff208241541aa87348bc30b1c57445df992a479c61c45d9876e32122ebc28f21d917362f185db14f9170610982b28897046415944038506100a159c2b3021a112c21391130d7a22d417082c5145632445cd8c21094634022d3cf4f1e8a0f8479645678ace07fa251c2931a51112e2258cd888fb169c3b8417382e642fa225cc91214228aa159c2b319fd0e3e2bc8278870f0c7423e8387071d0ace2258c91056628aa225c10d0896324422a82e309fa3412225cc911456112c66c84a30905169e85c926281fb03f41a4c3490015156e349836c8a83329c6528c3c839b07345d744c584ee173474d42bb899e0aea25dc2d1020d128e86b926282cb129484e87b708ce0592086cd0300bf0434091805e835b15448be405f9456017c2518c9080bf04345158c9100be43fc3b7909d023613042628aac80bf28ac08d80bd0982017c8508cd880bf1ac41e282cd06023dec02f8ea2821b06b417c810c835b32440d68a2b0947080c15943e583f20c0a0d6ccff021a28ac16681ad06021dbc84e8aad094a2f920d6ca2b035a0ace8498b9a835b28ac1668acb09420c042e885510ee242e485190a11a7601f40d682b307ca108c166830109461ddc3b687f11a29128e863931f08ca30b2159c3e50566308466c90c7231233d20d6c1bd2142128416683010ee2428c3bb876d09762b2c2e882df237642e469d821100fe1dd439d876f099e19bc48f81ad044204ec38285410ab61f6c39e84a318b62ca4065828b23a912ee2cc8d0109b233d421084bb197916668c882b28b0b170c2c2858305770aec8de410d821a082c64844618b4e1202086cc91021a04642308d1f145601c461585dd042607445d544619456084c2e08a6d003a2d2a0e6cbad0c262dba086c66f14561b042cc807117de30ac1698119157202a41098bab0356484c385909d021a43ec03a8c6b08c207346914599945604642cc45c1955a2e6c7b284a48b33084c2e78599169648641dc842917ad16662e083b90b31173e2338aac8b83170425287192172484c2148b888b8310a454d4599890248643db859914b516c61dc92188b5b3d9487d45a9832e3b22260c4c11559169e3dc90b9250d15a60438085171d0aee3ef8522800b001415d412d800a04b2005c0050015150e00286c48a4700143c944f5800a1eaa265c0050f8913169268d04898302a45f244bd86360f8a0e4d0a30cde072489744a3a5ce341224ec1ab1af61fe224dc7b90f8607e49714495844643b2225c3b719b1054e0a9904887f732b422543e59a0242f461043d18ee20db21ddc14322c90e3628d84f486331b5c85e43118dae4172187d2990f710c36338909d102a3614382430b859a400c84b931c853f0a9419e40ed800a177402890bd24ae204407180ed0db603f469d90f70e05080604691e480131a9c19b40078a2217b2002c29f129a0c2c24a8311061e0014003916c800b0c2c1c6800500121254100895311ea0b6425e89390632236498e828d0ee21ddc6b28f6d24ba428c3b685510ba201f424183b124c2248c402910306560df41d783d086170c3418583bb071a248c353833924da224a1ddc30b0a020e32186c00911e90c2e00488f5061a002447a849508c60c2c49c840d127d0c661c680050c760f4449c430b8ba20c2c18883e306321e8a1c6c60b12b10a7e305829f12b10c36165911f09290a7e20b8009092a0eec1f2860d061a0a7c1c688fc861b12541c688e0853f0b2c14f82fb050a12541f2860d071a0c344ba88c507f31a942e7430d853e002424a82d9061a118c18088fc87cb001424a8311061e188435289530cde08048b643bb840200149158953061b19bc24a8311061e45b2100c20109290a7e3bb876d0ee242e424a8423053e254c3bf80050d4a0d0405182f70cea) (q (ReplayFast.packedGroup 6 0xedc50945a587660edc4de457d85ae0c422bdc6b30bf515962328ab48a6b2b0c3d98aee8a3b0f347a8448f9a86298a239cd43138111262ec8a04871f1a941c7440187121002223c0150b8108d6311823488331a9c2f3436f85da0dba200c4d326410ebe353843f075d0d1e1668346875f0b841ce81d308721a1c2b581dd075e22721ebc44714650ef61658346874b350c5bd439d85c2074c344438d9a862e0a1a1c6fd00150ca62338a8886430b842fe868685630b342db4261a2fe27020f5ce03020d01361b0804c831f11cc0f5863b031d095616c831083b3488c4fe4015842600520eaca2f145227dc12689e6805300a45f441b38a6a011a0cec0871e89051e0ba8146831f07ec13f4189a56208220c2c4372339060623981ea82ab0ee458541478c7a09fa05fc4150799025e19f80971da6061c7f3409783223b1a049c48f0b523b6c0c78ff080db0cfc0368193030a3fda036d01703123f9a02ec24f0585014e19483768073282c4f88a07049a2782014c0a91561005620680150052281200ac479024e024c2ba8417005200e4101801500a6325464c92231871014e16f822d05de1d048fc92bf00da050c8ac40158072024c1018575002a00a416f81b70b560bdc029814922b2017417b81b700a6080c2fd8181082a0524108825900423b0c58184e70349024e23c81270052176420b80390126120c3db88151932171c19085de812711d407f8015007211e433a80a30c4216ac2f2854908be100422940158406005203dc475087900562068029140a105423c841700f61b0c01c8147161e17f42f78647024e00a404984830f6e205401c80ff017e005404b40bf812602fa0a3c41700f6105401485d9007211e428e83cd18f2049c0148039017e084420283a31d86141429e40bf89061edc40a8591012f177c64c407b8052281420a807b00721a9c20b80290126120c3db87bd213a1bd430e809715222a3c0a98a8a812f06dc353847305be16ac052861f07ae08c43128637017e0952049c3b918f101ee20a8479024e11e420b80390052176424187b921460f3428e86a70b56029430f85b9242a0e8c3498c7b20923202025c04b151100a601c82df08f2049c923847501ce1064206802903660bcc21e8cad028e025c0ec857d0af6105c3004029833a18ac20b8415042200a430685c7147e28744d982cb052e0e32014c03908f210642ba8211082a105c315840d024e11d40ce82df005211444d6807b080e0f5c21c8449055e3f348fa81550e5245f404983a480f7105420b90e900f6174495e9183091e183c565851b147901ee8748257055e3f3402e86d5089e16a41de8a3e805300e423c8127082a00a420b84190aea18ac2068475248e1b0c22e8b0f0bde17f41308407089201ec8d083dd21a6024e1d8807d03a901ee03d856501761ca40494261882a15d41ce826106860dfc05d807a802b0bbc00a40938126434a03dc0e705be3f3403d82b1216509862ba804721e2098400685a50d3118ae23c80390832049c0ce81df03020d042f281b70422189430683af02923b0c12c871b0ba226bc4d889a5051a1ff20dbc1b70ac510662068203083118063009254883311e420a83cd082a105c0ce84190c1a10142e3862b143a460451f86a3052e08444d9462b8832101423c841500724b7420b8127033a16ac2f286310c6e47ec8aa821104aa12a4060860f074628949598a3107660a5c95d8cd68c1f285450c85e11435106623c84150072105c093819d0c56164496d84830f861b7420c860e8c5711e431281268c1f28fc1b689fe8b0b27cc1d989f48acb0b7c1299159055e3f3228ec32f09ce14720cec40d08f20674093441383be2a0a1f1c42d08fd0c861778320833b080c1658039037a104c0ce85650ae60c0433980ff0ede1dc43bb881521721e7c3b692630b0a2c3c2e885fd0bde0f8c30782ef002a47121f1d1b100fa11fc241842d07620f8c18d83a88c1f33f467c91e718b116163f88ce08acb0b2c180860f07061ddc3b685850fe2343c2f08d10833b104c16580390b5617940ef80a50c560c042f285650ede1dc43ba877721721e7c851873b0eda46c403e82110ca6120c23f83b10772032c21683a906360f8c32a84d917d63184597828d02b21f84326819c8cab105466046538e962f8c62c8b2702b21f8492481e88c570b2c70390b92146498c66e8cd709b2337a209c2cb06020d043bb876d09061ddc3b683b90fe2104c66245858ee2428c3b78815126e33ec67e8be318de4a9c232869725d2133c2c2460f85960c043b890b924c63384232931e8bcb11d417b86a70d3e028c944858b075d0dae22e836a8bc3176c5654497a43643420dad0d108ce486a01cc4150072281420b803913ce183c4f38771217243442068a28807311e401c8126809702a45e74039881a105c01c85ed0772304465d8c791982431c1498cc3077a0b8c27e84ae8073105c23c80390ae6080c0da84830f6e1ee440a90b9009617842ef874123f617942288497161d17963458c048bc332848688c0e836b00e41018573082e11e4025862b08a22c3c0da874123f6125e85485bd014a125c1d441b5882e00e423c804b0c5611442de81b4892f01f490a41b5961e181c228820309061f0c36e81b483ab120c92587b8836b08440ea85b9060205ec38d85e080970b8c353861f09fa) (ReplayFast.packedGroup 6 0x3f401385390a5249c401e828700b605ec1a28b2b012e3ee406f8b9d038a3cf40c38e8881bf3ae41ac8fbc81b3037c106821b042a009c06c8b19029e3e4c0a684a7001a05c40978161004e3fa42a5837704e2333c66690ad18f905c6356866d0c4e18a4873828706ee09c402d4161981215dc11940d982c2086c1068027042a04bc38d8d8b018603647498b9d18463fa409e802f805e0cfa0b0c20d0436085407e86ad0b7e162c2c780c301b22cac6118e930e362e746c5817b02c204f43148399067e19b40b8802f09ce0a440e5837718f909d65e88cab003706ac00d412f959e04bc58f423398622d7c60d82b1181104be59e8557025d051e8568bb0826f29741bf8a7a80b7333c5c58c1318962f6463e866f00b503f610a80fc805f3f040178fbc81fb03f42118027043647b42d985af041a167c91a8551025e04dc0b0871a826f04dc0a340fd804e08342cf821b246a03f4938828702f608cc27092050afd08ce013821b23da16bc2da842925961c6c59e8aed16662c442f1859281fb009c10d85b30c0a08cc17880fc8467009c2a8821b041a04bc2d9859f026e16bc0a3c69d23da19d438d915d0f5e09d400b82e50a8e0b0a097cb3d160e2bb46978b3a81fb0a1c11d902a804f08545ce811701fa4c346498379155e0fc4119802701fa11742b8868d1d9a051c0978d170ab63192097c233041a19c401380fd08ba15c4346812f04f22fc401380fd046619c422e85710d1a04bc13c855b041a2f1a13cc2d5035646fc3b7830d074d051e01380fd0ae23b3467b802701fa051c12f83f104660b841e882790755051e17086cd0bde17f42b88205028e12fc1b543d185aa22cc18083a785aa1dbc3b8909d217249347a991b1020a014404580810da90de6119802705c203f436685d108ba15c43468ecd078e0e9c55d8ab7157211a41bc43a78466009c07e845d0ae21a3476683a71a2e344c3a191dc87831b748df43a7804e03f41d383ab88ba15c43468d06874f08cc236802705c203f436685d1078e15c413c8379041a2fba1bcc3cf23ba157440c83790f3e12f41ee427985aa19c40d591bf243e1dbc3b887b5020a427440a81010116020432a4233804e03f417084fd1a15009e61180270846047c10d8c93165604c467b422588ba1adc2b886850bd222d4152926b087e09e4396804681fb047c64986d119b5009e08f802701fa0f1c5d88b5f16fa08945da929f0dc61dc485c83aa844b1a9c28081730ba22e9426486bb16e217ec5d540fd96fa1b445c840279846047c08b869f01fa009c5468c3f195202bc65140fd804e49e434f80fd18da2aec2a2840d1a3d03f634f802701fa49e41128aaf09e610347a04225878e05cc6388abf0d8e35da0b9c5710d4e10fc27e8603054a163c34e85050b7d03f61e086d119da2a94057928a804f045c07e86c501fa1b9411280fd0d3e116c14983a70ae2009c20683d0804f0f1c14982cf08da4b542798e950ede18342c0909d0466493401380a502e62f9a1d3c69f00d61b4420683a6844b03f434f806b041a2fd207ecd0724de1a7c649806b1a1619c40d5825f059e1de43fc876f0ee242743828101044a2abc92686df1ea602b4055808b01f91a7e08f869e837f181c15281be8d3f1a7c61146e5841a2f42362c20d17e11a7e64982cf243e1b120dfc1a9075206fc34f43c1987e1b4462940918d4e10fc31080a30a16180a035c6a7087e0f0403540278122009a371cb5f17624c1c5d546e195da088c57d43ab881a49921bfc13d1491009e1d483ab065a0dfc01346dfa1724c0236ac0eb01f91b1661190d119ed1ae638f91668aef0be436a86b9185d102e2bb836a87fb0ff43d390ca87a30b2455d877915710ebe09e8afa87130cfc1c48fc280d710fc353860300d615ac36281dc873b1a9c20583ae864310fc353839d22e618e4190434d8522308a098c2cb069904be165812f026225f4471873f07a11b5e524828b15091b567f4829316751a5e0d586968da349b45ce46cba2524342364c08d16f91b1e14685448d8b0a0c7ec46bb879e0c9a35cc29715d90d0e1a180f28d4b04bc09887048d473d5c79883e11e8d16562ee82d30b2908ae77081911f9d002e115800a8d330a5c17e4697803647cc40346938a3601847464655a3ba1952345c13d1e7519de14b92ba8abb19c41e7876523b90d368688291069908f60d5867104790d26046855d1a85016e142822300b61fe211ec08d047a2b6a07dc34901f519567a9924d1a7e038c056861301f9156e309855a8c8f0cfc77c819520cd166e0718004873b1a9c21f839d0783129c1e043218c660a0c0ee83208783163c1e04149845a052416f859a89eb19c42e3876b0c2e186427a438f887e0cdc19c8579071e10dc32346539a862de2323c5e90d36163c023463d845a166a315cd431385188e3538339087e1884051850b03a50b0619c82c1087e074c21b858f0f99166e85191788293050c16f82f1045a03fc6ea81490506399c2cd83708c0308b417780ff05be375430044f5845613d2150c6b70f61092e150824a8c3f350c4dd461d9a862d2a307c61b0b8d180659b81ff2389179e65286111881179640591dd150d177e2318d048bb31aec1e440eda17a201c84e8f5301da493204ec09d0905138e27184e7262d09861308a308b832acc8bf8a568b6f206c8f345a98766))) (q (q (ReplayFast.packedGroup 6 0x9561d9838681fb0aac07e800504aa29c408f82db061a2d3c223846708fe1edc3dc909d123e377c1168bc884ab0aac08f82ab0426001407e82ab14d20b6c12a846708fe1edc3dc909d123e08b42068340861b0b6c16b84670cde11fc3dc90b92146247c08386830442070c39f425588ce0c3412a8b48861b119c16b831117c50b0690e8992855700145348bcf055603f215cd21b02c301442cd810481fb001413a8a6917d6047c15c930d08ce11fc3dc90b9058203f44ec821302c103f6233847f0f7242e43db8815061a084c23380fd23ba0bc2160c46708fe1edc84e86bf06420e74160834188ce273490e8b4b1bbe2d12186c46708fe1ee485c87b7213a0fc400a80fd2446171c9268f530c1a01441048bc511520b7c5a2403380660d0a178c61d17bd0b7e16a93010102041401986d484eb0014534846701ba2f3a07ec0fd13b9026617088b4800b001404c8119179d08ce22e85d88457184430d8bfc800b001404c822982323012036c5bd0b7201b20b6d21d16c502ee4f383b91821001608b8004814f096402283ed07b101de00391151ccd001608c809904660bc415980bb05be166403b816d0422188c64a800513e2269c30a8371014a1dfc0ac87b70e961d5c92885d6800b0f7c231847f0f7242e43db875711e230e464b8b050c2a175c13a8229014e00120b6c59905e20acc64a862308c611fc3dc90a3192e412464740bb823208aa03bc0ff045a164475e852506e201dc93e816d01750bf635387b08457026411982f10566118c1158a0485e30d0408c8015073a103464a8c8f140a2dec84d8c96835b34ec8eb807d03590aee90e8b988467045c119423f8bce1502119c099047e046411942918c2a27fa13cc463243a0522119c233140909d63ab874b051e30a492c91ea846732641198015088e171c30685910bcd091690e8b66847f046404c8c99013208fa0c6c5c725d6185c30c8583031908fe11f82b3048a18043078c38848b08cc502423f940a0054119c465045748745bd42278c22186c4fd41e5a14642e416c8d3b0d0601f42a8848c83bf185463a418d88ca11fc3dc90b9243a4a1c232847f0f72428c975867105b2063434081010575039633881ab05aa1dfc97585c7031a1edc3dc87c30b06186c2aa87052172040427a80e50209026608b809882870b840a141cb851a16da0a4c64b039a18545bb413b99d6185462b4099813204ec5df41438bfe1b3209dc13b0132274a09dc0990276050c0e5844717d2188c3bf87b70f86205436e84d1004608445704143813204ec5f481cb088e050c23181df059a11fc3dc87c30dba008c98e90a318de17449538551217205248d88ad700fa42ba0efc2df05961dfc3e186dd00464c7456f83bb1795072e8498b4682c3484c5a7414385be1dfc3db87b90f86205436e84d100460db45fb8ae1179a050c31e40998132279c04c82cb028e035e1808043088d026604c81610276035c0e582e101fe0bdc21f839d0d4e028c310858f07f639bc1b841cb81ba07262328a32836318442e3409981ae058417c8099073a066e1c582b282c304ec0b08a31033606c4223419b94620b3417c830115961dc43bb90a30eda28bc98985e10ba61dfc159819306e2077c05282cd06021dc485c876f15961284267866f041e46c4019840d138627e40d585530102396c38280e50259064e206860a82c3035c09d82cb06021dc485c815b02c217840c992131731064e17c82cb06021ddc3b6877f02cf10341594161a4262e7a0add2131741053e9098bb8829b0c549094147a1262d6a09dc2f905960c043bb876d082e1dfc159412f9776484c52040fda43a2d4206bc38b088d026622a90931745016e0218300809f1adc01ec45d079100be31c863303ae00ba00dc11f1846324c10d8b2b004e342410a8b9d052219bc013821522ea0bf43ba873b0ee21d143b7874b00360f1c1c180c3027a00f40d58273039201f42a885530aaa12140278101047e089c1df879d0a45013e0ad81e509de066a01ec20d17cd00be1d4910306560d9200dc20d0436087410a8027003616e42d78f0d005e2cf45678aed163e2b7407e866f05a61ecc2ab81ab100e47cc7f2402f842a086c00d8f0d0b5e16e42dd820d043a009c017834d192500be11990271f9240740b0813d1722051c04c83850a7214c4977900c8037083410d821d042a00f4013802f00362cf45678aed163e2b7433782d30d2e1eca00dc01b0276064c0c88fb71e0e362c36185b301b616f40c881931dda3c1c09d8ef50852016c1a8822b0cce108c781849f048a3a340e28b5e803704bc1488c3116be306c00d8bc0805f083410d821d042a009c11980fd230e00bc2de80931d8a3f22017c03d042a086c1068027043a08cc07e9187005e2c640a7814d1d8a129c04986c3004e003420b8429069609c402d402f8436083438d8d8b01863f247e08eb9067e00bc7de85b31d26013c06b8f350712059a0b8c7471a65051e0a38bb282c32df409e812f96fa09d464440fd967a2b3c58382b1163d037e2cf85b3014500f608f803c81b7036c06f819103263c0206fced7032a407a06dcfc31fc2065c75f403d81b600f206cc37f14b9016e6678b8b196e37fc63e403d81fa009c10a821b01b216ec2dc8f0d007a04bc0b08fe91f92026409e8b90807b03642d1821504363c342dc85bb041a) (ReplayFast.packedGroup 6 0x1edc3dc87c3102a42e436e824f10162cd437f836a809b013c02e85f50c9611e415086b7079213ec7fc84290ac20e7c2b58231079a011c82085291d3241b47fe804d1dfd013e027805d840e046403682b300ba0e3415dc3d708c60ca491082ba86530edc19443698566118c23f87b70f721f0c0a18369102a42e436e83b706f2202c9098b6a871b017403681190566120c0a182458f861b743dc90b90f6e2054231836906f2202c122802307ce2dca1bcc14f00460dae1c68c8c86d31edc40a846305760de451342bb901613444fd424f98a2498c61d41ed88c607b40a78023048a0a3c32b41ed9016134462f41438f861b743dc90b90f6e20541c2812ba4260dea02ec11900da0acc23182e105e611e43668397028615c42e885ef040a12fc1b5805d0762036c0e581a9063610ac295812a83970aec51a89f9244628e20d4c77f079e1f62095c18506ee0ea408a851522821c6a06dc1cb0efd01762b882e10d9a17bc1cb8205097e0dac27685d108f204640a1838300da190c159867b05e6076c215836f069e0f0c295805d022a06a40c28de906d20cfc32380db1d2604ac269853f0ab21f6c89687e309963f742c4861720a502fe1db9093171901b60368415017e03f605092da817f0464036841507b2039c03d809f081a4b74022814b017e0bcc7e684830f7242e40f6824f07f60f740e480fd0c3e280a1eec4830f861b741ee83f287f7030429e85090b7218b21f9d0071f0a3b4c181901907c2018463d43dd814a07c425a818b032e3fda0f6c2e10ce60bcc07f81ed05850f660aa84830f721f0c85c86dd06f6484c4eb437b958e2b141b68ad0817f11e405f436f8396120a036c2e10d9a0bcc07f86731f9a07b4161824f03e202642dc841500ba1c6c0aa405d85c21b342e880990ce6046417980ff0906072c0f881ed00ba01b20e5c7b921721edc40a81cb242626bc4d991e7134909e68d88a0083972b1c56a8ac503962b42121c64320ee3ff480e826518be184413c89fe83af0814116836f0486075c15e91c680e711fc3db909d0f724bac2e3924d1ea6040429f84f70c2e0fcc291916d00e60dea1e9c9a32426298a1e8d2ed16cd0efe23185ce872f129c254840a87270e4c1cb85be8777116419683a707de0f4c0eb43ad9a5a09621d5c4650bbd0e9e1968c1510090e6e2f58251073500c676d8f77202a00c47a143a5a0fe416c1fb8fac806300c4814439b8b920e6a0adc7b90f8642e485186dd0cfa056c33c8a0c873b2c0c58a8b1309b22c32010c093234600821c4cfab07ee41520a4c61102910e1e3dc90b90f6e20549098d3b16ea202c5dd4385934a202c4d941d385e603fc6d481d304ad02861dc84af01422e1a0aac15513590d0e69d9301139107ee0fd8713226d0a8e06282a2829f053c51f42a3a0aa3dec7a883ad20e5095625584a70c91059611082a282a71aac3d8402b82a609540158153000a059408f86bf261a28ac04f82618ad247442608f2682cb047c086402b82a600ac08f800500d20d0c1c2801502c907660ec8a3c82cb05941304385802a0d0c20b839d0413119c0b2837906ca271c2e392230c1a08244dc436588ce0d921bcc9cb06cb486c6a14343823e00542e0811f082e0e7400a83430f6e1ee440a90b9091e350c232869514be1834309820914a10d0e24183b725ea11fa0e7c467144e16b45cb402b82a6047c034802b02a6073c97b8a1e865348745c641cf881a105c98692f7053a0d940e78a28861b058408741cf85b2119c0e78311094a28ba015c15300d2001401542df8772266a015c2df023e2a7c119801509ae0b6c2b28ab314ae19bc0d582d708fe1edc92d802a85bf047c54f830d05be00542b28ab114ae0b5c188840d15550c3617586b30af608648ae91ad0b46024c52342dfa61a2aca0a9c153000a0b7c16585cf223d0b7e6488153882e054a13ac2df192d054e0a9812904e90b7e8bf8b7a85730b64233829d05724b1a13ac2df02a632141a1846708fe1ee485c83a4846f26ec2be8a0682a70b7c0028275081a054c1868329212a08da194c06715550c365538aa126264aec554828d0825054e1868ab280cf412440687a10bb60b640a9831100ce41ba16fc3290252324420b82de86cb02a451842df865204a4194806906f20b7c206836485bf119c0a18c8f08fe0a7496387b70f7202b440a90b9192a23c464c91e705be0d0c5bd4379865210341bc437f88ce0a7423f92c70f72325c47890b91c0605821bcc39d06cb0d0c233834d992a325c647857d16f50ca60028aad000a105c1944343842a111a194c32915590d0617084fc865310341a0832901ba2aac55985e121290ca61a08a91081a0b645478a8b06520c421a0ca89061b0e7415542f18ca631da160ca5f24da2a9a155c56501b909d60028a8881fb120488c87c305921b744e3836d137101a65df805f81fa001413a805f042601a212ac11f088d01a65a38069061a29a2034c25517d6047c0128233082e157c2a88429055601a416042ab88ce01a44da89d10556273a034c46717a601a424087b92172484c17880f7168909565398a4d14ea009418f823308ca15445358a67011a09542148a6480bf09d4109827501fa001402f42c193b60c7c4ea405f823e135c16d834300be118c160877f0f6e1ee484e91b506810b061608a4c86870fe45f542ab811a)) (q (ReplayFast.packedGroup 6 0x792036c087010a2952010c02115a10176206810c809f0fb41d64003800611e487c404d889211fc1d187b919022de495c8c768063282c11b8a0c8007045c0018371000600c40fa872e8063000c1b88031045a07c48af404585e2286c9318cb88063081c08c8003006200fc1b880b5014a11dc17981fb009e09642e2804d00ee430c32290e105ea455c88783ed0842028c38d82b5008a16f40aa807d074605da026c37103f600fc20a840d0c6e10148c190e10e36139c117804c809f000c0ae811900ba000c1b880b500ee34b48a084790e7201b421085bd0b660ea403387b90f8642e436e804f253a4b3a027c7c30dba013c0aa83a315e20db4581406d885608bc1bb405d9a5a000c08c8031007e105403d840d0c6218dc202814b05ea011c15e853d014616f42b1804d00ce1ee43e190b90dba013c96786ff18bd013e02e804e80cf120c2f685a9143d017613883a3052e1122027c7c30dba1ee485c802305e101360aa848307461ee4851839c807f11dc26340319ece000a010d213135d000e0268003045a05ac010915f0da60eac17983990b22183423c84290cc2149c332866308fe46ec69687b9058a42e4851803109ca07c40f981150b7e10dc2218107064a0f32018c47903ae08141e685bf0b8e1544341812e8043013408c84790d86000c116915f02ea1644306816b01fe076c01091bb04b20ab4696803f0756439431f84ab097205440078c15006203041a7842106ea11fc3db88150b5e0ea422f8381060e044c2d182a325d20f5a018c003009a046423c86c3004208b40b5825922be05d42c88d2d007e18fc2558151182a003c2e591bb055a0bcc01883bb07de10841e6923b086e2fcc2df4031a1ca11e436181a50c7e12e425583ab0c1a03fc0ed842b08fe0ddc3db87b90786205485c845f07020c1c089804f03e600c402e92e9029d017614b834c809f171c5a0812f166a019c592403f845a457c17981f11f990086116915f02ea16442e281f1096d000e103806d0006017420b83ab02320acc211804d08f210a423f83cd25ba465c3db87c30042205436e806f009e024c01f866b20ea107c820409385e643cc86d83450a1a02d40fe406f87ae17b44058584807f027c02783a30b4e00fc05f406d8006017420b83ab02320acc211804d0bee174423c84290cce19a423f83cd065e01bc3dc87c3004242e485186dd05e231bc37f8c4e80bb0174026811908f21b0c001825901260f3403680a1029601ea049c41505660eac1b4847f048a050a036c479079a0f6407e901d1dfe0fec0cb906c80bb1744026811908f21b0c00182f3012602847e6840d257a017403640a18566190c15d81d2812711e41d883cd09060dbc20a82450565000e10380a10006105c049825902a209548d1826923e234b417985bd01b606148a081148127028400184170232003460a82591a5a0acc1d5847f0042036c04985bb0ad9024e33683670125036e2de85b3075102fe50089f30206286a01fc03f10161bfc641403f810a2da2010c7b921721edc40a838524262b544058ac48007081c08c804d0142105c15983ab000617dc0a885d10cce19a4330847f017e008486d83a5007e40b47ce83f7202902fe3dc90a321721edc40a838524262b1c6378ad2800702842fb85f90006003420b83ab02320acc02685d105e603fc21486670cd2198423f90f3074a02fc0d280e7008a09442e4839b0586036c07081f70a2d036e17980db0229039e3dc90b90461036e2218437064502fe18d8d2d035202fc01f8edb032a3f2205fc7b921721edc40a838524262b32050c207014101ee073807a8143028406d83b1017e013408c82591a5a0eac32182b308f21b0c23f87b70f72205485c815b089e452c2b640a181b602fc026811901ce01ec1d884150142096460a81c91a5a0ea423f85510f72428c0c991d703b1036e05f804d023211e436180db081a0acc206864308b2443c1d681d307de110421e85b5074d036e05f804d023211e436180db05660eac24087b70f72205485c815b0c8611e421581d306ea113a0adc14f1016317a06dc04d017e046417984751f9a039c03d80b508f21b0c20a848304b21ee4696814b2172428c06d815b012616ec1fd415ba1b605fc2848513089e069420381ad19a5036e3e186dd0f7242e41bd9213135902fe0268119017e036c20683ab0762174421083ed014211fc3dc815b2172154412740db817e0ec42e8804d023211e436192bd04860acc1d581cb08fe036c0d487b70f721eec3e1815b0636205485c86d90dba15440f6824f875201f41a1424385e63f3402ed137082a01740aa40bf817e0464026910f081a0acc1d581430c86116423c86c308420fb424181d304860034979843d08860c8a121c7b921720acc23c86c305e643cc2dd8093034a07c408a8443064608c603e838704f1050e0a18480817f013408c84790d861d4405f82b308f2074c1e1842a83a7090c83b90db071102fe02692bd023211e436182f31f9a01b689b85d1082a0dbc02ed18301250136170804d045a457c0ba81d2809f118c24087b9217201b4118404d840e017408c84170566013c02680bf07ae10a42e3861b0b0902fe159846309021edc40a80bf070908c63158a20817f17d435b84fb1ff215842b58231008e14a474c8092809b013c08c804d017e1122036c4630902) (ReplayFast.packedGroup 6 0x17c019811700060be415984630efe1ee485c90d105964874002808316c20c447b3816c81071ccc002405f822e000c515877f0f7242e402f81190c5d017e08b8a2b0efe1f0c36e87b92172000c86891bf136d00ce02f803300ff0464647405f8066017c03dd0931731017e0198117145100ce019805f08ca125c037c003045101b608c800313c248745aa405f82323262019c03305d20012019c11700be115416582f9000600c401990b90ee21ee43bf82b300da2e8c0d084a316620d4c687406d839211fa02fc455000600c485c8771006613a463140338006309a018d0d113de484c5b2402d8006279a015c3b907662662012c2c90d31000e016823900060094018802b08c6001423f87c30dba46fc544402d823e08e4001802b005a00cc00282db07f2017c01281ab0062118c23f80430f721db433782d702ca247a019c239000600ac231847f0f7242e401980250062001402f83d301ca010e90e89a0806700c411c802d000600ac231800508fe1ee485c80b507a5009611c800300620014012811f14a60e2c01540258472000c0028479024e00c411c8003000a2644016847905b600cc53186af05d6009453082390006001401882d90cde00b4015846300be11fc3dc90b921463e0448f91b51a763d648eb85d1099e0884528808300fe096439f81af0086108c52c85d507c203ac09680931fe5010e0cf915c804b26442fa80db004a08cc52c806d013e10a496586a2806700c411c802d000600ac002805f031a171c530860d014100c60198031008608e4001802d0056118c963847f01ee1f0c14c86dd237e30e2019c239006200b408f800300be00ac97b829901f900c602180310472000c02f802b00de01ec12f846308fe1f0c36e91bf0f72428c85c87b7258e03d414e80ad015606ac70181eb0066022c05f8cb30cde3e042ea800a817f4b1c07a829d0156044203dc06f008600c411c80030056017c23192c708fe03dc3e186dd237e31140728c4280df00c4001806f05ce08b416d823900be00ac23192f708fe1edc3dc833d023e46d4520406f808600c411c800300be00ac97b92c701ee047c4fe80e513fd010e01681010532040402180310472000c015846308fe04a43dc87b7045a2e045c18051853e46d2021c0310472000c015877f05ce0b6c11687b700f61ee2018c239000600ac01680310086118c963847f01ee1f0c36e91bf0abe30e2021c239000600b401592c701ee0fe4050855f0c1a171c5bb4031823e00c401682330bea0b8411c800300be00ac8dd846308fe1ee485c92c701ee4bdc6a189f4806300b411c800300be00ac97b92c701ee157c4dc402d808608e4001800500a200ac3bf87c30dba46fc544811f0472000c002802d00a200ac3bf87b92172010c0188463243a08644d0806f25a5010e02880e6805b010c0188239005a0144001802b08c6001423f87b70f86205436e85e501ba46fc17e8a92808708e4018802d00a2000c01583f1000a02fc02140dd8472000c0028051006200b4015846308fe1edc40a85e50f7242e40a9811f07a5014611c80030056118c23f87c30dba1ee485c805f258e03d43db829d015a02ac06e805100620f7c07981028067380c07092ed2602240c01941038472380c0708105020e227c01940f3a37e0dfa06ec11f0472000c015846308fe1ee4851805f25ee0b6c018805107be03748dd85d101e64c0c51840f39392209c15c40dda58e03dc97b89fd106a0ae2028c23900620374016800300be0f7c015846307e20a7423f92c701561edc3dc87c301ee427485c86dd01e646fc1e8930101160142079c031005a040206ec11f01e500c611c800300560014081877f0f861b7401880dd237e044c54440dd8472000c0158463000a047c06e8a528207040c11c8003021e00c401584630efe1f0c36e91bf023e0d32089c11f0061043e087825f02060b5411c800300be06ac018802b053a1dfc96380ab0f721f0c07a90b90dba4c048df808b023e0c8464c81118ce2171c30b800a821f040c11c8003006200ac3bf92c70f8603dc36e91bf023e30e2081c2390062000c015811f08c603745bd41018472000c01592c701ee2db2018c239000600ac2318005020200c407382d5243a267c4ce8311134100c60808239000600ac231805f020608b408781110efe1f0c36e91bf00620b6c0c441119eca388a087c77f25ee1ee44e189c723fe2722081d2f70efe4b1c3dc80f7214627f44fc904913f5040611c80030056118c00281010642040c3bf87b921720f4c0d88a5f243a267a081c101064208e4001802b00be03cc97b8129141606c450740f38472000c02f802b02020c8411682e7261a082407981b1039d04061708239000600ac00281010efe1edc3dc8815217217941e984fd25a6484c52b41018472000c02f802b25ee03f696380f713ed03ce3bf92f70f6e0cf451f40e78472000c0028a5681c74bdc96380f71371008e55180231489010e0168a5f14a629440a9922314c5008e021802280a30444087805101c603cc37c854311a603dc47d40e1a13a19bc08886a502c1036e18f8126817f0efc95b83bc816b028430685c681430b8435b85f50d1210e4343866d113a1822049c4290e51000e10680028017119c23f87b90f6e4b1c14e81010e0a0144005407ba36a0cf45dd407783a22aca037d0a323b6)))) (q (q (ReplayFast.packedGroup 6 0x26dc97b8068806f015c5c6402f811601fa016c02d001606d4049402d801601e200ec2950cb5002e016800b0046007c0018aab003a00bc67d8cf92192307a017d30d08ce017c90c402d801602ec00f8a291556119c90c83b9085232ea00ec00b017628a2005c01d001600b401780371b4a476201bc00b003a00b401780a11a1900be00f8003005e0b5c01b84670622309201bc5cd03a100be0018a7f08ce05b2005c00b01760374017400b8176002c01780370142007c011930d08522a9c1db809c806f02ec00f899a805f008c986801f00060114233921d019d00b605d802f036a00b2017c01d0176007c0018066803b10a4005c01f000602ac005802f003a00da017c081001702ac00580bb003e000c16a802f08ce02d44f5831113d900be0178994815702ec011801f000602ac06f930d243a0274233865081bf265c4f180dd85aa02d2055c0bb0102008c986801f0006033c16780b50155036e98686bf09c60cba05ac0f1016902ae7b8899901e202aa040c3b90139019e4ca80a1133d002e05d80670016105c086400b8176019c00f800308c61dfc3db87b9213a42e485182d5243a43449768107132a27b407580ef0102377c33791d71f0217540e1800a80cf105c011820b261a1b0406d90d121721ee403340db813e007c00180cf029a0982067c99506ca279205fc30f0efd02ee08f8022816b119c867847e8167119c18c40af8496071a055c3b3063a02ac3dc847b085e10b418b40ab8f2a1e7c2194097984a476467c407b83de1dfa03cc01f14ad01be2878a5e807f119c019c3b700f5008e00f84790046049a017c0a10c81008e03c803f004600cc0178423012e000c206806b180a325464880af187100be019803f08460f1c0b9807908ce008c64b802f06323252017c023005d00fe0378023193200fc019409784ea321203cc01f00462a22037c423006500fe64a81b1007d008e0948023003e49b452b402380de00cc00f821b0846103401182c080df00cc0378129078e05cc00f807908fe10341df40798f861b7495a406f8252007c155403f881a3242019c03f003e2a242338032807f04a4037801f14ae00fc23f8aab01420efc20b8ab080df04a4026c01f008b000c53c403f87821f0a019c47f0f7242e401790d1191d00be0018c0480431174331866124d6159c342401f823203fc019806f0cea11dc00f83710842045c01091fb007e001405a8423005e17b42248a25215a28c201fc3eb07d20ccc22984a900f100be08b801f00661084211806f016a0084002840d0896118c1b8802f000e0112017c479079a11dc33a80ff0c42399c2d087ff0a9200bc88283a2804302d40378033084600fc3068421003e045c00180210bda112405d8a25254628c2010c01f016a000c172806f06e202cc01981170842108c23b8479007e10342258463079a19d407f847b0f7242e4851804d16320fac1f4845307023a742a6820704ee025c59780210a1e14d4573404d803e02d408b806f006610342258463007e001c210804588f61f0c36e87b9217211e41e6800302ba0e8c02680ab07ca011205ac06f06e2007c23b8675006603fc22d843f0d4e024405186210ad6142c2a483068157278c9098b56803f0464019840d022e112c0198003015602d400f83b90842108c05d802f9986143c660401f805e000c05a82e5022e01bc0198625045e007a017c003016a0b94055811700de00cc22c84770cea03fc1b88421084600fc24187b90f8642e436e80bf16320cb419583e90722458c15a8453005e0f541be82b7098a04e40d3871b025502fe03783710156120c3de86f5014a02fc06f8f6f019d02fe117806e803f0bdc33a80ff06e2108c00f91fb01ba458c01740ab80de000c0198117016a036c05f83b10896118c23f87b90f8642e436e81eb00fa00bc05540dd9d3a45bc3ac40db822e01bc22580b5017e118c019847b0f7242e40f5807d01b608bc01740db822e112c231847b00061f0c36e80aa817f189403740b580de00cc056c571012102ae50289e709d227da037c1190066045c03781668117272c1db8b9680ff000c4e58b9716ca01ee222848080df00cc03d807f00de0ee42108b8680df046423184810f861b743db881500fe000c037808b05a202ac056930716f502b69738b7e81570b441808b8281172d942688b6080ff053403dc07b022e270203dc11900f601fc037808b022e28bc9838a048117045c0198003084202ea03fc07b0232045c1f38a0480f7045c519406f884600ca02fc3b719ad00ce02f807f00de017c0198117015a02ac03d85ab014a0fc4002810b1386211c51a89d5052646fc0d5925d041e1dbc045808101d21d2c0f381e30b02399c0c0860d13f20afc0af80fa815b105c055c1170716112a037c05f00fe017c08b800300de105c5148b991b9a307c1498cf880df017c01981170006112c03780ab029a2d745d3850f1ece2ea2055c00313d228d4041c06d0efd01be399803280bf017c041806f0142046420b8c9481070b2c04182410009028686890b90f7202b2041c05f022e00cc2d584170106028486890b90f7202ac5cf80ad87c60c9a055d0d121721dc427482cb0946063c62f40a18006051a049c00316b5020e01690d121721dc427483030526063c4fd406d85264b9202fc11700be112c231877f0f7242e4868806c80bf) (q (ReplayFast.packedGroup 6 0x64a001c0030dc1036600180d88037000c00d40278006009a0f2c0030dad076e00186c883b3000c11d403b800600ea0ebc003050d074e001922c839f000c5a641cb800633ba0e4c00319b5071e0018cec836b000c51141b18006344a0d7c00317f506b60018c528353000c61f41a78006331a0cfc00319c5066e0018ab6832b000c63241938006326a0c7c00317d906360018d168313000c68c41858006346a0c0c003175505fe0018cca82ef000c552416d80062a320b5c0031955059e0018c8882cb000c63e4161800632a20afc00316bd056e0018c1a82ab000c6044153800630ba0a8c0031861053e0018c32829b000c4e2414b80062dc20a3c0031765050e0018a5c8273000c5c8413780062df2097c003174904b60018bb08257000c576412980062b3a089c003149104460018afa821f000c583410780062cf2081c003167d04060018b3281ff000c58f40fd80062c4207dc003128503e60018c5c81eb000c5f040f380062f42077c00317e103b60018abc81d7000c67840e980062fd2073c003176903960018cd081c7000c65f40df800632da06ec0031825035e0018bd8819f000c5c540bf8006048465540bb83fe09fa05ac003165502ce049806e8157000c5ce4093800604840138d090242023c04984230006048467f80030f5a33da050c003254902760018be6812f1aec54c40938006024c0908d068127020c049812100e1024e8568121011f000c611408b8006341a041c0030242009a040c3010ee2428c04b8d0c80ff000c5be8e71181101ee001813680f3000c954407780062df45048c09160e322409e83b5067d01ce0018a2c80e3000c684406f8006324a036c003155d01a600184ac80bb000c038405b85124a6a01fc00319ed00de113805c8017000c00540338006349a017d0a51c45005623584c280170ebc5b840059a16000e00182030015000e034802f000601fc0028033001601fc00280150eee1db4061877f088d00ce061800b088e02fc0d88c8f08463252017c02f00fe001400180330fe100be0178a0480670b1c88b400380fe0014005802f00060b1c06b400380fe04640018c98803f4c340934015858e0c02001c01f002a000c03f820300090056017803300d200540cd4033803e01a4602401f80fe00cc7be803f001600cc00f802f006d00fe019800b00d2007c0178447192e01ec2118c8e806f111c211803f0efd00ce017807900de00dc056806900da00cc163801500b60aca019c0150566118c5058033191501be037800b006e1174004406f80d201b40378069002a0acc036877f0f7242e432c90d124c63392037cc9d0016434418a844680db00dc036845b0012002a036c02f00de1dfc036803700e601a400582e309fa1122039c037047201a424187b9217201cc00582e309fa01da03fc02f00f301a43af4077814209246434015802a002a039c62f140d00de03b807300d200bc0058015006e0aca03bc069005e01cc00580150566143c64a407380163434039802f00d2005404182b280e701a464b406f888e002a034c2130015019e284827e80bf07fc6c6405d852228fa029c5330786014a02bc2c705f5013615392fc805706ac0154023804632c430a8c44808b0f3c07880f91fc500fe3dc87c3093642e436e90d109d231a201bc4630efe07e41a3402f842a002a016c68f047d00ae16a834880470fc42f3401f8d6e0e3a00ec0691781004e140869a8017000c00e801f002602ec016802f14ae119c0058023136e00ac40886db08e500ae85e8429138d008e1db84608017007400f800b005602ec0168a5708ce004c0178003004612043dc90b921464a1c7c089b70bba108c4e3402f800629844e4803f16c500b600e802b003e004c005842300062e545ac8a5501662e4a011c5a5137e0ee45c240138016116c011801d005e004c5cd80bb0046002c017802d003a01ac10592c901c62d12017c02d003a00ac05d8467005e000c4e0803716b500b600f801d14ad00ae05d800b0056013402e402b8efe1ee485190b90f6e427403380bb00160e0c011801f003a000c02680571bbe00ac5d082d91a761a0c340807d0aa217444028b1906561acc02f90bd000601140168b5280bf137c5b04057949e01bc530404da61a008a021d07901d900ae3bf87b921461edc40a8467005619bc16c86830d02133c0398ba280572edc8ee8bba803b002c2108003017600740338a1324261c54409802b1986304485e8cc0805702ec00e802b08ce008c5099219261a17b200ec02b0176119c00185b1003a019c51784670b6211fc3dc90a3217a279a016c53708050076021802b08ce16c405d8a3100ce00ac23385b10176008c005801f00060b7435f930d08b647a4344809f0ba200b41b280cf08fe26ac00e87ba805b27ac4d790910d1500ae00584210176008c00f8079009a00ac9868ab30bba01dc4cd402b803e008c05d802d152e1acc23c809f224a00ac28e402d803e2a5c01680438432008a016c0790006007c05d802d00fe017c2328043217a015c408407f8176008c00f800305ba1afc98692ad013e44940158f3b027a023c4c74079803e2ac4033c4230015015e00f86db0eda015c16f8480805b2a0453b802d1329007636c801c80bf2a045608a4b0bba42f428d82951efd015e23283d2805b0ee4275400b805a002c5cc40458006) (ReplayFast.packedGroup 6 0xf2c2c686690b7d008635b8031003a0084986926b116a0a9c15282a9238e011c0ff805f04f605bc10f4021803a1adc01085bf252a007435b8021092216fa010c6b70062007429885290a76011c01086b7090d00c62f4823508721a12010c21f05da06e42a7843b0d0a437c32f9240803b168c33d84270006157c013803d0d6e167c91f80730852007417c82dd262e046498682130416086406d92ad0cc2027c046827f02c6362c0a280651e4a3c7c78e8f171e423a4c14d401d8cf6109c00186b7003a22d4010804c803b1adc01e859f0086084410384270cf6000c20b8429247e157c20c8581003a17c41978fdf00ca012200ec027082e0acc214923f0d0a1a1c3368437054e0a943069297024e149408a8157014a0124032831b006200740f481ce803b459c00e818f008a03d2018c74d0e9e42e440e86910061012606e80e502ca033c06f823d01ad010e33d84270006167c35b80270092087c02181f30d0e0a9c89f40498cf6109c00186b7004e0ce419b8661086e049c177827f02c6045201ec67b007a1244001403d807a167435b804908ae015c86f4049807a1adc02488b500af0a9c152866104f901260139294807b1674214803c808717c4297403d8d6e04cc2c68027079900ce3948252803f16540214019803233e42f18d0c8033006409181d8803330d42b782cd0101002e0ed816680130b3416b8136800701c40a4801f00060024109814900ba002c00bc2d105960552005c01f029201c4001805d0012002c00b816702b604c40cf865d02e1005e0a4801f000601740058017035e055493190bb02f9005e0a4801f0006017400580170352088485c87710341005e22690b90ee205f4037400b83ae04ac07f810f00ae1132004c05d001204ac09480ff00ee07ec09481ab01fe0b3c0888119022629bc226400980120174005807903ae023400b807702ce0bec3b890b90975005e09b8e1f0271002e0ad807702bd002602e86730d7e0b7410581fb255a0124182800902f205ec00b8019096612c40dd4009811a030c04f80091e6605640d6802b0295002600481591e7a06447434009801606ba001c14900e2007c001930d21dd000e2b8930d018601740eb809d0006002435b86b5062649ac112813300f20a9415485d10bd20bec3b890b90062087c10284bf008e14a42df83b1078600cc095810109920442019c0c300f20bec3ba873b0dea1dbc3ab82270076018406880d3014a3f340fe82b302ae144c30d8199002209bc0e2822302bd002622e80331ece002402d403380ba4c34001809d03ae00cc1018b0f0452474c3038303044e05ec3b78771217208fc0ac8fef1f32028c1358131059608ec21881528067424c0554003813a4c3402e81d7018615c49888091081a0acc01986430022383c01e8079084219fc17d8fc70ede02ac07181c10e0a000c0308ed8807b4c340eb820306061dbc40a80f91016053c07481250205007e0388149020a00f400f40a3831a065201ec20700790276986806e80f301e41688154807b00f4108805ba61a030c0f8805d00b61a9c05680a30c4213f428082370c0e16042e282c50ba20bec32287710b5642e4052823f093a052c0af84c9025d016e06181f100de0c0c3b8805b1b7e039a02dc3030ede017403c80f9013a016c045403d8d6e108c09985d1261a00f4037803f01f21324047401f8292030c038801f020b052408280c30432049a0a2c14500d90236061808c82a309b47ad4105829201c408c806f02a2058408c805d0d6e108c0cb81ad0466067c08284c9217217443b883390ff204e20cbc15102c21adc211824921721dc40cb80f9050a13243fc85d1067202aa0cbc4e90329058602e808e82a304640a8816100dd05c606181f102d7497c0e44161839203e423e84e882a3030c08c81f100ba056c92f815480d301a40a8414980e2009c039408d810e023409c414581520272018c03103090426856808a81db017411840af8c22077a04ac14903990226083812922fe03fa03fc11701d901de0b880771b9a055203bc1711b9a0e0c0de80c3013e05c4044810f00fe02bc078819300ee3c34210842302ca1a4c0b0407780ee4b143a44077818606f41c1809f00fe02240b880af01e2064c0878095028a15440b5930902c210840b280770a3616ec79b40af859e02bc084417181120e0c0de80c303e2017404f81b524da01fc0cb8f29018607c4044824701e23ce40c985f302d605c40a24197821e3c34211819701e2064a0dac05d02aa0b246a190b90ee20c040aa408d810a02340da41b38a5a06ca120d007201e0d54769423f803a43440c7423b8596053c7f58184846f05540d48193049a058202dc05b2126057a082c2cb24c604140ad80f1033d08ce0b3815b050a06b2118c1550326431c0b54229821e04ac365810080af42ec02b403b807604c40d34227835e04c40ca4221a4c606b2092c2c702fa1dcc24a406584420e8c032812484430e8c110835f06a23bb2110cee106b240c2107c46b0619082602890fe805b00b40118ca6829b051c013814c80a308b43b780510ee107ee105809c832f3cbc79581971d0902be388870f0e8e1d5405741f981521ae471141f7824602d20c6c1850c2606320fac25900fa3ada0f8c1ef011601bc149808e83df017403941ed83520a3c0b041eb835a0a2c07f41e78846))) (q (q (ReplayFast.packedGroup 6 0x1e04280c303e2001c0b5806e800f01bc0048073010a07c40038dcd0155001e0048085024e014c0db815d045e189431d8283000e00ec195842a810f01c403ac075011d014e0db86250c760a0c0038052810b021400e8423053208c2042c08703de0214314812706e2399c13f80a50b02055c16583010ede1dc43a590b903d2108c11f4087882e0a640594085882e021414c8092810b1bb4093407f822e01ca03dceff012a415203ac10900dd01ae001806f011601c43bc806b000901a695792d680a33b9c0488ef0809f40fc82980951df900ae77780911df5009e00e80ec804b0154136914c8043003419a401b9e0641a404c90568017002c01081fb004a0b4c00d8026804b086401582130252008408c80d903f602a40d58309060a00948e7402b804204f4013c2130155009684e8e97249a040a010c21d03de023a005c00b261a0874034821300164c340a382cf0432041c09e81fb0037021413987490db64c02005c11902460864109800b003607ec0108087043a027c10580bd028a3c640a280bd013e07bc7628f1b1d06062c78e4021805604a200dc01b043207da00dc1230426002c10c81fb00ba01ec054801b030e02ac0d581e3259a1d3200dc1fb0426086402e807b0152002c043821d019a1bc4379909d217201d48bb830500363a5c0d580aa8037350c073400b82460722004c009004e002c0e5804f05f20854012400b80a2013c004800b003601fc2ab821b01fe19dc0e3401b8036008408b8051009e002403f8557053205dc10480ea80ff12840274051809e0be4010800b00360854061814d043604a433b812d018601440a64021843a008403f811702d901fe010807f022e086c0f2407f842a008403f8d650112155c05540898012072203fc02700fd0086010821d0012086c0378003011237fc0f5408980060ac40e44021842a087409b80c3029a002c10d81290cee04b420b80c3029a04dc166810b019d00260138071042a087400483c7041a086c00d808901e6073c25083010ee242e401081c3236102260448215043a086c00d806f078e06ac004802189420c0456585510ee217440fa80208113006c10a821d0436002c09b81290cee04b4028814b0516045c20b80c680a304dc0048299022e039c0a180510601013e08f806e8017086c005803e804b009c05f926d028d002e10a80c9043a009c0278089041a07240558027001649b405f400b80121ecc2ab880f10261d1c36e800b004a0804077400b81e6002c8f240c7826e052c0c085450285013e06385b300360854027931881a302648d9853d1faa14240c38ff4818f03241e3821d01a2031c00d82150842103402783c7041a4c642d7803b1b16420413f40d18036085480e8edb084202b4027900c818f074c063810e8193105c00d8027043a032408b806f05320b2c211830103120614028819a8193085410e811703ce000c00484230336065408080c90361033e0948137029606040a180c988d603dc440817c818f074c0f6401586c2005205dc3b5002902b61af801481470d7400a409d86b6005204cc3590029025e1ab8014812b0d5400a409186a20052046c33b002901de1b1801480bf0dcc03b40438086017a040c6b104b9018e1598063021901e603c80811eba098c7ba408184ca054203cc6cf1ed501de20e8f9680cb0a4c4ef40498b2e01249478f1c805300a451740618c0e43c2022c0450029017e01381ee80b700dc5154059822e07ba02bc0950c2a18440e88c74809303240638e88808b09049078ecf06b24012021c2e1007b1af445a403b86ee019400a402f863a0052010c7451c710056010801518f1008609180e2802b010c010804919820164071801517b610742f08bd4802b00ec50980e300760be4159802105960124660803d083a005454e85e115310086021803b05f20acc022802101c6015c3548451078a13f41a081731fa2160408d802f13c62d5c0fc8a76805f0b2c0248cc100760a4c35d8097005e2852022c05700420124660805901c60f141a08173177a1aec5ea40438822038a010c05f0076008450d80491982038c16582f90bc2285420482b300b60112010c0590076017c0218a1d01c61ac4508804919820be422b9113137a008456d85510526437c17089e280bf428465a405b86021dbc33786a5215a1dc485c909d041e3efa02cc0e30a3e015e662804380b2010c8498b868087015c66182cd0602038c01d82f900b6311c3b7881510160acc021803b01c60be4146830b257611a415984091975016e3e58c1101c6017c856805a80bf015c02f803d1539017e02b8059058e11b4261820317b5016e2138cc080b300ec509405781c6444c02b8b8724da32d202bc0e30092330435e8099082200ec17c82b3260e3042024c42701c5011608d89968087103c660403d8236038a01dc12101c500c616682ff0ede11b484f877121724aec85680e0803b19ec00e842700050076213801c804328044de8a11023a273a00ec021003a15ac2b081ff0d6e16bc33685d10b6a0c7c2b8855f082e10a4965827f0fee019406e81a70a4205fa010c027024e00742b980270ac215ac17780bb073207740b78175043d007600e86b7007a00842bc8031066e10ec6f680470a5216fc889821306720844228923f00b2105c21480bb0fee06940b2803b01f900f600e86b7004e) (ReplayFast.packedGroup 6 0x190c039826718bd008605d802f0339007e05a930a803702d40048053004a026c97985750036039c06e8fdf26160e4a00dc009004a4bcc00680b50182001c02980910566008403a801f003600640338258803f01d48d092bd007608448c1401b803e4b5c00d4025816a0304003800900a60244159802100ea01f4012803707421ca421a85bf04b2422c01cc0190037006c01c809d012e3bea01cceef00ee414201bc0750076005404587f70696422c28885bf00e609fc2a882670c6a31ca012c0b50182014c96f805c804701d406f8019003d008603a80cd013e4bcc099803d0086174421a80d50c0e43cc01d8005230601140d985c5009e01341338c670a422ff2003c0b5018202ac004801d0122014c0038021004a420406b8022804b009401d402180be0082011c0ab01ca02d43fb82b30c9609fc03980230c2204ec8508036804b3e5c008400780a2014c00480ab016a001c099802526164204227402580a6007401280318156000c83a80991e25009604780ab018200740298011004e4b5c95780410e52096405a80910566192c51b856f0092193c06582cb0061001e028800700fe192c05a80c1257a46dc05583450c0a1744004809100a60acc0138729086a42a4053803304b60134012802ba0c641dc04c8f14804b192c02b805a800f02ac06080b500a201fc325930d007a010c05482a7054a0b143038345236e020c047827d004e192c30391b7068a10d485492af004a001c024805a804b0acc3258607236e0d1401c8055005a009401582071512323c61c804b07f90156325828d0526300411580308073192c01c828d00c9014603f864b014a02d406080ab01b6015402880ab0182192c01386050e5210d485484e7014e438401982a501a5015603f808f0012029409980ab016a029406d80270156029405a80db00aa030432592c3018202ac39480d1017a029405a80db00c60284347864b04b2004428c85a30b5e4b5c10b80010082000c042808d0a7e07542c380c50fca02643b18e9108023b0202ac0a501b2168c0084051814a028403f803d0a0201c41528435093200ea002c0051f42021c7584005800a02640568f9e806b01bc01a8f8b01323e3201ac06f01c601dc7c4402580a241ac782809920b100560518089002a01dc7d04021a616009a002c0051d59004601080e1002202647834021a0da415404e8efe8023025c070400b815e01aa000c001003a014c005400180a6000400e809520e1000607380012086141c067400181263b8c01080c70662008406387291d7e133475a840500220ffc05980c907e2355c28c8001072a3a3c87480351d9604d402a873121ea050411c80251e16468403040258c9a0092010c7f71d96008405f83ed1e16122474f83f51fbe3ad40088f0904da19340f08c5f00da2fa2049c09301cf02d40608021819e43cc253802081cb0304198409380ee007481d406f81263a9a028c06f1de201dc829404f809e014405680992069038e04e80971d4d038682d80771de500962e1802481bf19a430240238c86008c03940a39d623ab40518eb28197343c64c8293184d005e7918f7901963a82001c0170005025604a800280bf017c001403d807a000a06ed11100050206040800280c7018c00140db89aa000a06cc25d0005035e278800281a739b400140d18a3e000a067d24f000503368898002819311bc00140c78812000a060c41d000502fe20d8002816b104400140b3881e000a055c425000502a635e8002814b1ac400140a188e2000a048c1230005023e08d800280ff0f14001407b8916000a03ac427000501ce03980751dfa028c7824075802a02b48354073a08a3b9c03b903e80df025c04e8efc80d734ac30d8c7280bb1fd401340538926000a00ec4910007000c029400b9e1e41c404c905e8007002c001400581223aba001c05d003a43bc00280750005007606184230039019e394802680b30fd48e5403f8a7a0304033402780b201ea00bcef3084e104420e849120aa01dc02c905b0e524b5c09080411e92032c7ea807720b6137451580170a7a08444e081c50b5e417a00bc07720b6137429685050a0603448318081135e18444d94005823201bc0028117007e07c40f780170cf6009c206806b056500fe2118026806311a484c8694804f01fc0618119003b07bc047801d0142000a00ec06f03de005c00e808f03e20bec3b890b921a200fa00ec1ef00e60074052802702aa424c018815e814b064c8498031025d009e0f7801721a242e43b88301004e01ca03dc07b2081009627f8024812b02b42498f0e81273aa404b8ea48117024c04580ad01463b52049d0071da6005480b408b9d9e01dc80440899f4e02b47d14087812a3e92004c121001102168398f1120f60264985906080e3010c0b984fd0a0215c421f81be80db42047ef90be80b3016404880991dd1016677980ad206d007e00f90511df6025481e402b8c0e460a00fc01f20660264772401f815a00aa003d01b1db202648094005806201c4055909300e6045c0038005003e01b427c822d067a0a9493991be803f424c03980fb011e024c08b806d003e105c0454031806201c402c808f218e02140434031800e01c4002806d0412001c03680710062023c03890c7010b108c01f4031811600148568031011e0a5c0b480b4800f001c029c00900e5)) (q (ReplayFast.packedGroup 3 0xacc0028729002e004496b800f001a007c00c82590ba200ac0168acb0015006600a8007018201d406f80190061007e06180750266010c05c86072306068c103802900f2317a00bc07509b6017c05892dd0071001632180050076011402782670b5e319c1d4802118a9004e047807b016a005400380c100ea006c00b803b0026168c04090c31d3a0f6c2828046802f005c04080d3055e0a9401985a3184a00d40788cf8802f1ca406880c321860cd419780b700e200a4870801704b20062009c0a100ea00ec2d180810d4214148f78645055e0a9400985c504ae008a00ac00700ea02d40738053003e016406d808b002a) (ReplayFast.packedGroup 2 0xab003a0024000800700ea28ba000c053011e0054060801b001616bc2d180010006030c01380690189000e0298005002a030403a801b0006009c04c872909ba3c447488ec1007e060c09f400b80a60054008400580a602d40618015000e030403a801b0026190c047809100f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26375 : (runProg 6 (evenMask 217) (s26375,get4 s26375 0) p26375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h46 h64 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R Z7622 u64 64),(R u1 Z3 1)⟩,⟨(R u88 Z1229 88),Z4849,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2218 108),Z5597,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2993,(R Z6504 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u14 Z255 14),Z4295,Z7844,(R u14 Z255 14)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5246,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5715,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6712 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4543,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5362,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z5825 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3422,(R Z6869 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z988,Z4702,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5462,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z6098 u64 64),Z2787,Z2787⟩,⟨Z3635,(R Z7207 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z7720 u92 92),(R u65 Z29 65)⟩,⟨Z1254,Z4869,Z1254,Z1254⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5626 u39 39) u103 103),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3026,Z6548,Z3026,Z3026⟩⟩,⟨⟨(R Z298 u78 78),Z4364,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1477 29),Z5278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2500 49),Z5737,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3261,(R Z6745 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4590 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1735,Z5387,Z1735,Z1735⟩,⟨(R Z2651 u56 56),Z5855,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3467,Z6895,Z3467,Z3467⟩⟩,⟨⟨Z1019,Z4782,Z1019,Z1019⟩,⟨Z1968,(R (R Z5486 u39 39) u103 103),Z1968,Z1968⟩,⟨(R u120 Z2871 120),(R Z6200 u74 74),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3710,(R Z7354 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4018 u39 39) u103 103),(R Z7747 u64 64),(R u65 Z68 65)⟩,⟨Z1317,Z4903,Z1317,Z1317⟩,⟨(R u109 Z2318 109),Z5660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3047,Z6596,Z3047,Z3047⟩⟩,⟨⟨(R Z352 u103 103),Z4443,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1498 93),Z5312,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3308 120),(R (R Z6805 u64 64) u68 68),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z907,(R (R Z4628 u39 39) u103 103),Z907,Z907⟩,⟨Z1789,Z5416,Z1789,Z1789⟩,⟨(R u49 Z2688 49),(R Z5980 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3525,(R Z6984 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z1102,(R (R Z4805 u39 39) u103 103),Z1102,Z1102⟩,⟨(R (R Z2055 u39 39) u56 56),Z5516,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2893,(R Z6276 u75 75),Z2893,Z2893⟩,⟨Z3763,(R Z7516 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,Z4210,(R Z7793 u64 64),Z160⟩,⟨Z1362,Z5220,Z1362,Z1362⟩,⟨Z2382,(R (R Z5685 u39 39) u103 103),Z2382,Z2382⟩,⟨(R u108 Z3081 108),Z6664,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z406,Z4491,Z406,Z406⟩,⟨(R u93 Z1533 93),Z5339,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z6842 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z954,Z4654,Z954,Z954⟩,⟨Z1834,Z5440,Z1834,Z1834⟩,⟨(R u120 Z2762 120),(R (R Z6027 u64 64) u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3586,(R Z7084 u92 92),Z3586,Z3586⟩⟩,⟨⟨Z1167,Z4827,Z1167,Z1167⟩,⟨Z2156,Z5554,Z2156,Z2156⟩,⟨Z2964,(R Z6408 u92 92),Z2964,Z2964⟩,⟨Z3817,Z7552,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7691 u92 92),(R u1 Z16 1)⟩,⟨(R u88 Z1235 88),Z4854,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2269 108),Z5603,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2997,(R Z6516 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z263,Z4326,(R Z7852 u64 64),Z263⟩,⟨Z1417,(R (R Z5260 u39 39) u103 103),Z1417,Z1417⟩,⟨(R u108 Z2472 108),Z5720,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3207,(R (R Z6720 u68 68) u92 92),Z3207,Z3207⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4551,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5373,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2605 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3430,(R Z6874 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z993,Z4727,Z993,Z993⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨(R Z2809 u56 56),Z6132,(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3644,(R Z7257 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3990,(R (R Z7729 u64 64) u92 92),Z35⟩,⟨(R u29 Z1266 29),(R (R Z4876 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5633,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3032,Z6558,Z3032,Z3032⟩⟩,⟨⟨Z308,Z4373,Z308,Z308⟩,⟨(R u93 Z1486 93),Z5284,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z5744,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,(R (R Z6758 u68 68) u74 74),Z3293,Z3293⟩⟩,⟨⟨Z830,Z4599,Z830,Z830⟩,⟨Z1750,(R (R Z5391 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u120 Z2659 120),Z5868,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3493,(R Z6903 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z1042,Z4789,Z1042,Z1042⟩,⟨Z1973,Z5492,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6214 u74 74),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,⟨Z3724,(R Z7374 u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4022,Z7761,(R u1 Z89 1)⟩,⟨Z1327,Z5203,Z1327,Z1327⟩,⟨(R u109 Z2322 109),Z5666,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z6606,Z3051,Z3051⟩⟩,⟨⟨Z360,Z4452,Z360,Z360⟩,⟨(R u29 Z1502 29),Z5317,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z5773,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z6812 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z927,(R (R Z4632 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1814 u103 103),Z5424,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),(R Z5992 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3533,(R Z7008 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R Z1117 u24 24),Z4811,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u120 Z2075 120),Z5529,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2928 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3771,(R (R Z7521 u64 64) u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4224 u39 39) u103 103),Z7805,(R Z165 u12 12)⟩,⟨Z1374,(R (R Z5227 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2394 45),Z5691,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u108 Z3092 108),Z6676,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u14 Z465 14),Z4506,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1582 93),(R (R Z5344 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z6847 u64 64) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z962,Z4666,Z962,Z962⟩,⟨(R u108 Z1846 108),Z5444,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2770,(R Z6058 u92 92),Z2770,Z2770⟩,⟨Z3595,Z7101,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1173 u24 24) u31 31),Z4831,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u108 Z2164 108),(R (R Z5563 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2973,Z6426,Z2973,Z2973⟩,⟨Z3830,(R Z7582 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7699 u92 92),(R u65 Z21 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4859,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5609 u39 39) u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3005,(R Z6528 u92 92),Z3005,Z3005⟩⟩,⟨⟨Z277,(R (R Z4338 u39 39) u103 103),Z277,Z277⟩,⟨Z1424,Z5266,Z1424,Z1424⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5726 u39 39) u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3232 u64 64),(R (R Z6730 u64 64) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z4560 u39 39) u103 103),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5377,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R Z6880 u64 64) u68 68),Z3455,Z3455⟩⟩,⟨⟨Z1003,Z4769,Z1003,Z1003⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R u120 Z2820 120),Z6150,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3656,(R (R Z7271 u64 64) u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,Z7735,(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R (R Z4881 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2304 45),Z5645,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R Z6567 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z323 u39 39),Z4394,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1490 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z5751,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u120 Z3298 120),(R (R Z6771 u68 68) u75 75),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4612,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R (R Z5396 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u120 Z2665 120),(R Z5956 u68 68),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3500,(R (R Z6916 u64 64) u74 74),Z3500,Z3500⟩⟩,⟨⟨Z1065,Z4797,Z1065,Z1065⟩,⟨Z2030,Z5500,Z2030,Z2030⟩,⟨(R u120 Z2880 120),(R Z6228 u74 74),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3739,(R (R Z7396 u64 64) u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4040,Z7773,(R u1 Z99 1)⟩,⟨Z1351,Z5210,Z1351,Z1351⟩,⟨(R u109 Z2326 109),Z5673,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,Z6616,Z3061,Z3061⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4467,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5324,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2528 49),Z5782,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R (R Z6830 u68 68) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z932,(R (R Z4642 u39 39) u103 103),Z932,Z932⟩,⟨Z1819,Z5430,Z1819,Z1819⟩,⟨Z2734,(R Z6006 u68 68),Z2734,Z2734⟩,⟨Z3542,(R Z7015 u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u88 Z1122 88),Z4817,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2110 109),Z5537,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6378,Z2946,Z2946⟩,⟨Z3794,Z7531,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4256,(R Z7811 u64 64),(R u1 Z200 1)⟩,⟨(R Z1383 u31 31),Z5232,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2411 109),Z5701,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6686 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4521 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1592 93),Z5353,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z5810,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3392,(R Z6854 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z972,Z4683,Z972,Z972⟩,⟨(R u108 Z1855 108),Z5449,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2774 120),Z6068,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3615,(R Z7122 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u88 Z1180 88),Z4838,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2189,Z5578,Z2189,Z2189⟩,⟨Z2983,Z6436,Z2983,Z2983⟩,⟨Z3850,(R (R Z7587 u64 64) u92 92),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7709 u92 92),(R u65 Z25 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4865,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u108 Z2279 108),Z5616,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3016,Z6536,Z3016,Z3016⟩⟩,⟨⟨(R Z294 u78 78),Z4347,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1437 u12 12),Z5270,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2492 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,(R Z6738 u68 68),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4583,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5382 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z5845,Z2628,Z2628⟩,⟨Z3462,Z6887,Z3462,Z3462⟩⟩,⟨⟨(R Z1010 u24 24),Z4775,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1961,(R (R Z5481 u39 39) u103 103),Z1961,Z1961⟩,⟨(R Z2839 u103 103),(R Z6180 u74 74),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3675,(R (R Z7321 u75 75) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,Z7742,(R u1 Z43 1)⟩,⟨Z1307,Z4888,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6582,Z3043,Z3043⟩⟩,⟨⟨(R Z348 u103 103),Z4422,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z5759,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3302,(R (R Z6795 u68 68) u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4623 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨(R u120 Z2671 120),(R (R Z5968 u68 68) u75 75),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3506,Z6956,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1083 93),Z4801,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,Z5507,Z2048,Z2048⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6256 u75 75),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,⟨Z3759,Z7496,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,Z7785,(R u1 Z104 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5215,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2360 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6628 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z4483 u39 39) u103 103),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5330,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2532 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R (R Z6837 u68 68) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z941,(R (R Z4647 u39 39) u103 103),Z941,Z941⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R Z2755 u56 56),(R Z6016 u68 68),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3575,(R Z7055 u75 75),Z3575,Z3575⟩⟩,⟨⟨Z1146,Z4823,Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z5546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2957,(R Z6398 u64 64),Z2957,Z2957⟩,⟨Z3800,Z7542,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4282 u39 39) u103 103),Z7835,(R u65 Z233 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5239 u39 39) u103 103),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2435,(R (R Z5709 u39 39) u103 103),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6700 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),Z4527,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R (R Z5820 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3412,(R Z6859 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z983,Z4691,Z983,Z983⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨Z2778,Z6080,Z2778,Z2778⟩,⟨Z3619,Z7149,Z3619,Z3619⟩⟩,⟨⟨Z1190,Z4842,Z1190,Z1190⟩,⟨(R Z2210 u44 44),Z5588,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2988,(R Z6494 u92 92),Z2988,Z2988⟩,⟨Z3857,Z7607,Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7625,(R u1 Z5 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4850,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u108 Z2220 108),Z5598,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2994,(R Z6510 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u14 Z258 14),Z4296,Z7846,(R u14 Z258 14)⟩,⟨(R Z1412 u75 75),Z5249,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5716,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6713 u68 68),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4545,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5363,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3424,(R Z6871 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨Z2802,(R Z6100 u64 64),Z2802,Z2802⟩,⟨Z3639,(R (R Z7216 u74 74) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,(R (R Z7722 u64 64) u92 92),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z4871,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5627 u39 39) u103 103),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3029,Z6550,Z3029,Z3029⟩⟩,⟨⟨(R Z299 u78 78),Z4366,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5279,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u49 Z2502 49),Z5738,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3263,(R (R Z6747 u64 64) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4591 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨Z2652,Z5856,Z2652,Z2652⟩,⟨Z3488,Z6898,Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1022 88),Z4783,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1969,(R (R Z5487 u39 39) u103 103),Z1969,Z1969⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6204 u74 74),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,⟨Z3715,(R Z7356 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4019 u39 39) u103 103),Z7754,(R u65 Z71 65)⟩,⟨Z1321,Z5198,Z1321,Z1321⟩,⟨(R u109 Z2319 109),Z5661,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3048,(R Z6598 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z353,Z4446,Z353,Z353⟩,⟨(R u93 Z1499 93),Z5314,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3313,(R (R Z6807 u68 68) u92 92),Z3313,Z3313⟩⟩,⟨⟨Z920,(R (R Z4629 u39 39) u103 103),Z920,Z920⟩,⟨Z1811,Z5417,Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3527,(R (R Z6991 u64 64) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z1105,Z4806,Z1105,Z1105⟩,⟨(R u120 Z2068 120),(R (R Z5524 u39 39) u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2895 49),(R Z6280 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3764,(R Z7517 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4220,(R Z7796 u64 64),(R Z162 u12 12)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R u45 Z2383 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3084 108),Z6668,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4493,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),Z5340,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z5797,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,(R Z6843 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z957,Z4656,Z957,Z957⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨(R u120 Z2763 120),(R (R Z6028 u64 64) u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3589,Z7089,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z4828,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5559 u39 39) u103 103),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2965,Z6412,Z2965,Z2965⟩,⟨Z3818,Z7559,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7694 u92 92),(R u1 Z18 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4856,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u108 Z2270 108),Z5605,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2998,(R Z6520 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u14 Z264 14),Z4331,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1418,Z5261,Z1418,Z1418⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5722,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3208,(R Z6721 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5374 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z6875 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z997,Z4730,Z997,Z997⟩,⟨Z1943,Z5468,Z1943,Z1943⟩,⟨(R u120 Z2815 120),Z6138,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3645,(R Z7259 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3991,(R (R Z7731 u64 64) u92 92),(R u1 Z36 1)⟩,⟨Z1278,(R (R Z4877 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u108 Z2289 108),Z5638,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3033,Z6560,Z3033,Z3033⟩⟩,⟨⟨Z314,Z4378,Z314,Z314⟩,⟨(R u93 Z1487 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z5745,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3294,(R (R Z6766 u68 68) u75 75),Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R Z5392 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u120 Z2660 120),Z5872,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3495,(R (R Z6906 u74 74) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1044 29),Z4790,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z5494,Z1974,Z1974⟩,⟨(R u120 Z2877 120),(R Z6216 u74 74),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3733,(R (R Z7376 u64 64) u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R Z7767 u64 64),(R u1 Z90 1)⟩,⟨Z1328,Z5207,Z1328,Z1328⟩,⟨(R u109 Z2323 109),Z5667,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z6608,Z3052,Z3052⟩⟩,⟨⟨Z366,Z4458,Z366,Z366⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5319 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2525 49),Z5774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R Z6813 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z929,(R (R Z4638 u39 39) u103 103),Z929,Z929⟩,⟨Z1815,Z5425,Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R Z5996 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3536,Z7010,Z3536,Z3536⟩⟩,⟨⟨(R Z1118 u24 24),Z4812,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u120 Z2076 120),Z5530,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2933 113),Z6352,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3773,Z7522,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4226,Z7806,(R Z166 u12 12)⟩,⟨Z1376,Z5228,Z1376,Z1376⟩,⟨(R u45 Z2395 45),Z5693,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u108 Z3095 108),Z6680,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u14 Z466 14),Z4510,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1583 93),Z5345,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2558 113),Z5806,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R Z6848 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z967,Z4671,Z967,Z967⟩,⟨Z1847,Z5445,Z1847,Z1847⟩,⟨(R u120 Z2771 120),(R Z6060 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3596,Z7105,Z3596,Z3596⟩⟩,⟨⟨(R u88 Z1175 88),Z4835,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z2173 108),(R (R Z5564 u39 39) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2976,Z6428,Z2976,Z2976⟩,⟨Z3842,(R Z7583 u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7703 u92 92),(R u65 Z22 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4860 u39 39) u103 103),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u108 Z2276 108),Z5612,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3006,(R (R Z6530 u64 64) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z283,(R (R Z4339 u39 39) u103 103),Z283,Z283⟩,⟨Z1426,Z5267,Z1426,Z1426⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5727 u39 39) u103 103),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6734 u68 68),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4563,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5379,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z5838,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R (R Z6882 u64 64) u68 68),Z3456,Z3456⟩⟩,⟨⟨Z1004,Z4770,Z1004,Z1004⟩,⟨Z1954,Z5478,Z1954,Z1954⟩,⟨(R u120 Z2822 120),Z6152,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3665,(R Z7285 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,Z7738,(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R (R Z4882 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),Z5646,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R Z6568 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z340,Z4401,Z340,Z340⟩,⟨(R u93 Z1491 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),Z5752,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u120 Z3299 120),(R (R Z6773 u68 68) u75 75),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5398,Z1761,Z1761⟩,⟨(R u120 Z2666 120),(R Z5958 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1070 93),Z4798,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,Z5501,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z6232 u64 64) u74 74),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,⟨Z3741,(R Z7490 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,Z7774,(R u1 Z101 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5211,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2328 109),Z5675,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3067,Z6620,Z3067,Z3067⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4469,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5325,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z5786,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R (R Z6831 u68 68) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z933,(R (R Z4643 u39 39) u103 103),Z933,Z933⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨Z2743,(R Z6008 u68 68),Z2743,Z2743⟩,⟨Z3559,Z7029,Z3559,Z3559⟩⟩,⟨⟨(R u88 Z1133 88),(R (R Z4818 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2115 109),Z5542,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2947,Z6380,Z2947,Z2947⟩,⟨Z3795,Z7533,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4276,(R Z7814 u64 64),(R u1 Z207 1)⟩,⟨(R Z1386 u31 31),Z5233,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2420 109),Z5705,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4522 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1593 93),Z5354,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z5815,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3393,(R (R Z6855 u64 64) u68 68),Z3393,Z3393⟩⟩,⟨⟨Z979,Z4686,Z979,Z979⟩,⟨(R u108 Z1858 108),Z5451,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2775 120),Z6070,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3616,(R Z7123 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u88 Z1181 88),Z4839,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2205,Z5579,Z2205,Z2205⟩,⟨Z2984,Z6440,Z2984,Z2984⟩,⟨Z3852,(R Z7596 u64 64),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R Z7710 u92 92),(R u65 Z26 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4866,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u108 Z2280 108),Z5620,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R Z295 u78 78),Z4350,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1438 u12 12),Z5271,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2493 49),Z5733,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3258,(R Z6740 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4584,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨Z2648,Z5846,Z2648,Z2648⟩,⟨Z3463,Z6888,Z3463,Z3463⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4776 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1962,(R (R Z5482 u39 39) u103 103),Z1962,Z1962⟩,⟨(R u120 Z2868 120),(R Z6184 u74 74),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3689,(R Z7323 u75 75),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,Z7743,(R u1 Z44 1)⟩,⟨Z1309,Z4896,Z1309,Z1309⟩,⟨(R u109 Z2315 109),Z5656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6584,Z3044,Z3044⟩⟩,⟨⟨(R Z349 u103 103),Z4427,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1495 93),Z5304,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3303,(R Z6798 u68 68),Z3303,Z3303⟩⟩,⟨⟨Z883,(R (R Z4624 u39 39) u103 103),Z883,Z883⟩,⟨Z1773,Z5409,Z1773,Z1773⟩,⟨(R u120 Z2672 120),(R Z5974 u68 68),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3512,(R Z6958 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z1091,Z4802,Z1091,Z1091⟩,⟨(R (R Z2051 u39 39) u56 56),Z5508,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6260 u75 75),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,⟨Z3760,(R Z7500 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R Z7786 u64 64),(R u65 Z126 65)⟩,⟨(R Z1358 u74 74),Z5216,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2361 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6654,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4486,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1527 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z943,(R (R Z4648 u39 39) u103 103),Z943,Z943⟩,⟨Z1828,(R (R Z5435 u39 39) u103 103),Z1828,Z1828⟩,⟨(R Z2757 u56 56),(R Z6020 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3581,(R (R Z7057 u75 75) u92 92),Z3581,Z3581⟩⟩,⟨⟨Z1148,Z4824,Z1148,Z1148⟩,⟨(R u109 Z2128 109),Z5549,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2958,(R Z6399 u64 64),Z2958,Z2958⟩,⟨Z3810,Z7543,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4284 u39 39) u103 103),(R Z7839 u64 64),Z244⟩,⟨(R Z1408 u92 92),Z5242,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5710,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3158,Z6704,Z3158,Z3158⟩⟩,⟨⟨(R Z534 u12 12),Z4529,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5358,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2588 49),(R (R Z5821 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3413,(R Z6860 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z984,Z4692,Z984,Z984⟩,⟨(R Z1894 u39 39),(R (R Z5456 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2779,Z6082,Z2779,Z2779⟩,⟨Z3620,(R Z7151 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1193,Z4846,Z1193,Z1193⟩,⟨(R Z2211 u44 44),Z5593,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2989,(R Z6496 u92 92),Z2989,Z2989⟩,⟨Z3859,Z7609,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z7688 u92 92),(R u1 Z7 1)⟩,⟨(R u88 Z1232 88),(R (R Z4851 u39 39) u103 103),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2223 108),(R (R Z5600 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2995,(R Z6512 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u14 Z261 14),Z4308,(R Z7847 u64 64),(R u14 Z261 14)⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5717 u39 39) u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3205,(R (R Z6714 u68 68) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4548,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5365 u39 39) u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2603 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3427,(R Z6872 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z991,Z4722,Z991,Z991⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨Z2805,Z6119,Z2805,Z2805⟩,⟨Z3641,(R (R Z7240 u74 74) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,(R Z7725 u92 92),(R u65 Z32 65)⟩,⟨(R u29 Z1260 29),Z4873,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5629 u39 39) u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3030,Z6552,Z3030,Z3030⟩⟩,⟨⟨Z300,Z4367,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z5740,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3291,(R (R Z6755 u68 68) u74 74),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4592 u39 39) u103 103),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1737,Z5389,Z1737,Z1737⟩,⟨(R Z2653 u56 56),Z5866,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1028 88),Z4787,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1971,Z5489,Z1971,Z1971⟩,⟨(R u120 Z2874 120),(R Z6210 u74 74),(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3716,(R Z7362 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4020 u39 39) u103 103),Z7757,(R (R Z87 u68 68) u74 74)⟩,⟨Z1322,Z5199,Z1322,Z1322⟩,⟨(R u109 Z2320 109),Z5662,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,(R Z6599 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z354,Z4447,Z354,Z354⟩,⟨Z1500,Z5315,Z1500,Z1500⟩,⟨Z2522,(R (R Z5767 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3317,(R Z6809 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z924,(R (R Z4630 u39 39) u103 103),Z924,Z924⟩,⟨(R Z1812 u103 103),Z5419,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3528,Z6993,Z3528,Z3528⟩⟩,⟨⟨Z1114,Z4808,Z1114,Z1114⟩,⟨(R u120 Z2070 120),Z5525,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2921 113),(R Z6284 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3765,(R Z7519 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4222 u39 39) u103 103),Z7803,(R Z163 u12 12)⟩,⟨Z1369,Z5225,Z1369,Z1369⟩,⟨(R u45 Z2385 45),Z5688,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3086 108),(R Z6672 u64 64),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1552 u78 78),Z5342,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2555 113),Z5799,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z6845 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z959,Z4662,Z959,Z959⟩,⟨(R Z1840 u44 44),Z5442,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2764 120),Z6030,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3591,(R Z7096 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z4829,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5560 u39 39) u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2968,Z6416,Z2968,Z2968⟩,⟨Z3820,(R Z7560 u64 64),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R (R Z7696 u64 64) u92 92),(R u65 Z19 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4857,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5606,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2999,(R Z6524 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z267 14),Z4332,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1420,Z5263,Z1420,Z1420⟩,⟨(R u80 Z2476 80),Z5724,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3209,(R Z6725 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z4558 u39 39) u103 103),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5375,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z5835 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z6876 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z998,Z4732,Z998,Z998⟩,⟨(R Z1946 u46 46),(R (R Z5473 u39 39) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2817 120),Z6146,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3649,(R Z7266 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,(R (R Z7732 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R (R Z4878 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z5642,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,Z6564,Z3034,Z3034⟩⟩,⟨⟨Z317,(R (R Z4390 u39 39) u103 103),Z317,Z317⟩,⟨(R u93 Z1488 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),Z5746,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u120 Z3295 120),(R (R Z6769 u68 68) u75 75),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4602,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R Z5394 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u120 Z2661 120),Z5935,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3496,(R Z6909 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4791 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1975,Z5496,Z1975,Z1975⟩,⟨(R u120 Z2878 120),(R Z6220 u74 74),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3735,(R (R Z7387 u64 64) u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,Z7770,(R u1 Z91 1)⟩,⟨Z1330,Z5208,Z1330,Z1330⟩,⟨(R u109 Z2324 109),Z5669,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6610,Z3054,Z3054⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4462,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z5320,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z5780,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R (R Z6817 u64 64) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z930,(R (R Z4639 u39 39) u103 103),Z930,Z930⟩,⟨(R Z1817 u103 103),Z5426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),(R Z5998 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3538,Z7011,Z3538,Z3538⟩⟩,⟨⟨(R Z1119 u24 24),Z4814,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2078 u103 103),Z5531,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2934 113),(R Z6358 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3774,Z7523,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4250,(R Z7807 u64 64),(R Z167 u12 12)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z5699,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3100 u92 92),Z6682,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u14 Z476 14),Z4511,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z5808,Z2575,Z2575⟩,⟨Z3384,(R Z6850 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z970,Z4676,Z970,Z970⟩,⟨(R u108 Z1849 108),(R (R Z5446 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2772 120),Z6062,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3613,(R Z7118 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u88 Z1177 88),Z4836,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z2176 108),Z5567,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2978,Z6430,Z2978,Z2978⟩,⟨Z3843,(R Z7585 u92 92),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R (R Z7704 u64 64) u92 92),(R u65 Z23 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4861,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5614,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3009,(R (R Z6531 u64 64) u92 92),Z3009,Z3009⟩⟩,⟨⟨Z286,(R (R Z4340 u39 39) u103 103),Z286,Z286⟩,⟨Z1428,Z5268,Z1428,Z1428⟩,⟨(R u49 Z2490 49),(R (R Z5729 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6735 u68 68),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4568,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z5842,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R (R Z6883 u64 64) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z1005,Z4771,Z1005,Z1005⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨Z2828,(R Z6166 u64 64),Z2828,Z2828⟩,⟨Z3672,(R (R Z7291 u64 64) u74 74),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4001,Z7739,(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z4886,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5650,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3041,Z6572,Z3041,Z3041⟩⟩,⟨⟨Z343,Z4404,Z343,Z343⟩,⟨(R u93 Z1492 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3300,(R (R Z6774 u68 68) u75 75),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z5402,Z1762,Z1762⟩,⟨(R u120 Z2667 120),(R Z5960 u68 68),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3503,(R Z6948 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1076 93),Z4799,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6244 u75 75),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,⟨Z3756,Z7493,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R Z7775 u64 64),(R u1 Z102 1)⟩,⟨(R Z1355 u92 92),Z5213,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2357 109),Z5677,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6624,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4471,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5326,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),Z5788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z6833 u68 68) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z934,(R (R Z4644 u39 39) u103 103),Z934,Z934⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨Z2752,(R Z6010 u68 68),Z2752,Z2752⟩,⟨Z3566,(R Z7030 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u88 Z1134 88),Z4819,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2116 109),Z5544,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z6382,Z2952,Z2952⟩,⟨Z3797,(R Z7538 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4278,(R Z7816 u64 64),(R u65 Z221 65)⟩,⟨Z1401,Z5234,Z1401,Z1401⟩,⟨(R u109 Z2421 109),Z5707,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6692,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z525,(R (R Z4523 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1594 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,(R Z6857 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z980,Z4687,Z980,Z980⟩,⟨(R u108 Z1861 108),Z5452,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2776 120),Z6072,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3617,(R Z7126 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u88 Z1184 88),Z4840,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2208,Z5580,Z2208,Z2208⟩,⟨Z2985,Z6444,Z2985,Z2985⟩,⟨Z3854,(R Z7604 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R (R Z7711 u64 64) u92 92),(R u65 Z27 65)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4867,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5624,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3021,Z6540,Z3021,Z3021⟩⟩,⟨⟨Z296,Z4352,Z296,Z296⟩,⟨(R u29 Z1470 29),Z5275,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),Z5735,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,(R Z6742 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z812 80),Z4588,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1723,Z5384,Z1723,Z1723⟩,⟨(R Z2649 u56 56),Z5850,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3464,(R Z6890 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z1014 u24 24),Z4777,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1963,(R (R Z5483 u39 39) u103 103),Z1963,Z1963⟩,⟨(R u120 Z2869 120),(R (R Z6192 u74 74) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3691,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,Z7745,(R u1 Z45 1)⟩,⟨Z1310,Z4901,Z1310,Z1310⟩,⟨(R u109 Z2316 109),Z5657,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z6588,Z3045,Z3045⟩⟩,⟨⟨(R Z350 u103 103),Z4436,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1496 93),Z5305,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u120 Z3304 120),(R Z6800 u68 68),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z894,(R (R Z4626 u39 39) u103 103),Z894,Z894⟩,⟨(R Z1787 u39 39),Z5410,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,(R Z5976 u68 68),Z2678,Z2678⟩,⟨Z3517,(R Z6960 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1095,Z4803,Z1095,Z1095⟩,⟨(R (R Z2053 u39 39) u56 56),Z5511,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6272 u75 75),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,⟨Z3761,(R Z7513 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,Z7789,(R u65 Z127 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5217,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3079,Z6656,Z3079,Z3079⟩⟩,⟨⟨(R u88 Z395 88),Z4487,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1530 93),Z5335,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R Z6839 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z944,Z4650,Z944,Z944⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R Z2758 u56 56),(R Z6024 u68 68),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3582,(R Z7066 u75 75),Z3582,Z3582⟩⟩,⟨⟨Z1160,Z4825,Z1160,Z1160⟩,⟨Z2133,(R (R Z5551 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2959,(R Z6400 u64 64),Z2959,Z2959⟩,⟨Z3811,Z7544,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z247,Z4286,(R Z7841 u64 64),Z247⟩,⟨(R (R Z1409 u75 75) u92 92),Z5244,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5712,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6708 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4531,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5360,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3417,(R Z6861 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z985,Z4697,Z985,Z985⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6084,Z2780,Z2780⟩,⟨Z3632,(R Z7162 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1200,Z4847,Z1200,Z1200⟩,⟨(R Z2212 u44 44),Z5595,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,(R Z6500 u92 92),Z2990,Z2990⟩,⟨Z3860,(R Z7611 u64 64),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R Z7689 u92 92),(R u1 Z11 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4852,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2241 u75 75),Z5601,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2996,(R Z6514 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z262 14),Z4316,(R Z7848 u64 64),(R u14 Z262 14)⟩,⟨Z1415,Z5255,Z1415,Z1415⟩,⟨(R u80 Z2470 80),Z5718,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3206,(R Z6718 u68 68),Z3206,Z3206⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4550,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5368,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2604 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3428,(R (R Z6873 u64 64) u68 68),Z3428,Z3428⟩⟩,⟨⟨Z992,Z4726,Z992,Z992⟩,⟨Z1937,(R (R Z5465 u39 39) u103 103),Z1937,Z1937⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6126 u92 92),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,⟨Z3642,(R (R Z7245 u74 74) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3989,(R (R Z7726 u64 64) u92 92),(R u65 Z34 65)⟩,⟨(R u29 Z1261 29),Z4875,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5631 u39 39) u103 103),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3031,Z6556,Z3031,Z3031⟩⟩,⟨⟨Z306,Z4368,Z306,Z306⟩,⟨(R u93 Z1485 93),Z5282,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z5742,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u120 Z3292 120),(R (R Z6756 u68 68) u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4596,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1749,(R (R Z5390 u39 39) u103 103),Z1749,Z1749⟩,⟨(R Z2654 u56 56),Z5867,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3491,(R Z6900 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4788,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1972,Z5491,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6212 u74 74),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,⟨Z3719,(R Z7371 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4021,(R Z7758 u64 64),Z88⟩,⟨Z1323,(R (R Z5200 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3050,(R Z6600 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z357,Z4450,Z357,Z357⟩,⟨(R u29 Z1501 29),Z5316,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z5769,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z6810 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z926,(R (R Z4631 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1813 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2714 113),(R Z5990 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3531,(R Z7000 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z1116 u24 24),Z4810,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 Z2072 120),Z5527,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2927 113),(R Z6288 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3769,(R Z7520 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4223 u39 39) u103 103),Z7804,Z164⟩,⟨Z1370,Z5226,Z1370,Z1370⟩,⟨(R u45 Z2386 45),Z5690,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u108 Z3090 108),Z6674,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4502,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1580 93),Z5343,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z5801,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z6846 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z960,Z4663,Z960,Z960⟩,⟨Z1845,Z5443,Z1845,Z1845⟩,⟨Z2768,(R Z6036 u74 74),Z2768,Z2768⟩,⟨Z3594,Z7099,Z3594,Z3594⟩⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R (R Z4830 u39 39) u103 103),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5561 u39 39) u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2970,Z6420,Z2970,Z2970⟩,⟨Z3823,(R Z7580 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7697 u92 92),(R u65 Z20 65)⟩,⟨(R u88 Z1238 88),Z4858,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2274 108),Z5607,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3002,(R Z6527 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z270,Z4336,Z270,Z270⟩,⟨Z1422,Z5265,Z1422,Z1422⟩,⟨(R u108 Z2478 108),(R (R Z5725 u39 39) u103 103),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3211,(R Z6726 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z4559 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5376,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z6877 u64 64) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z999,Z4768,Z999,Z999⟩,⟨(R Z1950 u46 46),Z5475,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2818 120),Z6148,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3651,(R Z7269 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,Z7733,(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z4880 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z5644,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,(R Z6566 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4392 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1489 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),Z5750,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3297,(R (R Z6770 u68 68) u75 75),Z3297,Z3297⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R (R Z5395 u39 39) u103 103),Z1759,Z1759⟩,⟨Z2663,(R Z5954 u68 68),Z2663,Z2663⟩,⟨Z3498,(R Z6911 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1057 29),Z4796,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1976,Z5498,Z1976,Z1976⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6224 u74 74),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,⟨Z3738,(R Z7390 u75 75),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,Z7771,(R u1 Z92 1)⟩,⟨Z1342,Z5209,Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z5670,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3056,Z6612,Z3056,Z3056⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4466,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z5322,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z5781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R (R Z6829 u68 68) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z931,(R (R Z4640 u39 39) u103 103),Z931,Z931⟩,⟨Z1818,Z5428,Z1818,Z1818⟩,⟨Z2731,(R Z6000 u68 68),Z2731,Z2731⟩,⟨Z3540,Z7013,Z3540,Z3540⟩⟩,⟨⟨(R Z1121 u24 24),Z4816,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5534 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z6360 u92 92),Z2942,Z2942⟩,⟨Z3793,Z7525,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4252,Z7810,(R u1 Z195 1)⟩,⟨(R Z1382 u31 31),Z5230,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2409 109),Z5700,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6684,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z477 14),Z4520,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1591 93),Z5350,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z5809,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3385,(R Z6853 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z971,Z4682,Z971,Z971⟩,⟨(R u108 Z1852 108),Z5448,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2773 120),Z6064,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3614,(R Z7120 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u88 Z1179 88),Z4837,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2187 u74 74),Z5572,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2979,Z6432,Z2979,Z2979⟩,⟨Z3845,(R Z7586 u92 92),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7706 u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1244 88),Z4863,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5615,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3011,(R (R Z6532 u64 64) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z292,Z4342,Z292,Z292⟩,⟨Z1431,(R (R Z5269 u39 39) u103 103),Z1431,Z1431⟩,⟨(R u49 Z2491 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z6737 u68 68) u92 92),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4579,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5381,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,Z5844,Z2626,Z2626⟩,⟨Z3460,(R Z6885 u75 75),Z3460,Z3460⟩⟩,⟨⟨Z1009,Z4774,Z1009,Z1009⟩,⟨Z1960,Z5480,Z1960,Z1960⟩,⟨Z2831,(R Z6168 u64 64),Z2831,Z2831⟩,⟨Z3674,(R Z7312 u75 75),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R Z7740 u64 64),(R u1 Z42 1)⟩,⟨Z1304,Z4887,Z1304,Z1304⟩,⟨(R u109 Z2313 109),Z5653,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z6580,Z3042,Z3042⟩⟩,⟨⟨Z347,Z4419,Z347,Z347⟩,⟨(R u93 Z1493 93),Z5293,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z5756,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u120 Z3301 120),(R Z6793 u68 68),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4621 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z5403,Z1763,Z1763⟩,⟨Z2669,(R (R Z5964 u68 68) u74 74),Z2669,Z2669⟩,⟨Z3505,Z6953,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1077 93),Z4800,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,Z5506,Z2045,Z2045⟩,⟨(R u120 Z2883 120),(R (R Z6252 u75 75) u92 92),(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3758,Z7495,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,Z7784,(R u1 Z103 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5214 u39 39) u103 103),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2358 109),Z5679,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6626 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4482 u39 39) u103 103),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1509 29),Z5328,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R (R Z6834 u68 68) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z936,(R (R Z4646 u39 39) u103 103),Z936,Z936⟩,⟨Z1824,Z5433,Z1824,Z1824⟩,⟨Z2754,(R Z6012 u68 68),Z2754,Z2754⟩,⟨Z3572,(R Z7035 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1140,Z4820,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z5545,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z6392,Z2953,Z2953⟩,⟨Z3799,Z7540,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4280,(R Z7817 u64 64),(R u65 Z232 65)⟩,⟨Z1404,Z5237,Z1404,Z1404⟩,⟨(R u109 Z2424 109),Z5708,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4524 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1595 93),Z5356,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3399,(R Z6858 u68 68),Z3399,Z3399⟩⟩,⟨⟨Z982,Z4690,Z982,Z982⟩,⟨(R Z1867 u68 68),Z5453,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2777,Z6078,Z2777,Z2777⟩,⟨Z3618,(R (R Z7127 u64 64) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z1186,(R (R Z4841 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2209,Z5586,Z2209,Z2209⟩,⟨Z2987,(R Z6448 u64 64),Z2987,Z2987⟩,⟨Z3855,Z7606,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7718 u92 92),(R u65 Z28 65)⟩,⟨(R u88 Z1248 88),(R (R Z4868 u39 39) u103 103),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u108 Z2282 108),(R (R Z5625 u39 39) u103 103),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3023,Z6546,Z3023,Z3023⟩⟩,⟨⟨(R Z297 u78 78),Z4361,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1472 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2498 49),Z5736,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3260,(R Z6743 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4589 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1734,Z5385,Z1734,Z1734⟩,⟨(R Z2650 u56 56),Z5854,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3465,Z6892,Z3465,Z3465⟩⟩,⟨⟨(R u88 Z1016 88),Z4781,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1967,(R (R Z5485 u39 39) u103 103),Z1967,Z1967⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6196 u74 74),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,⟨Z3708,(R Z7353 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,Z7746,(R u65 Z67 65)⟩,⟨Z1316,Z4902,Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z5658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3046,Z6592,Z3046,Z3046⟩⟩,⟨⟨(R Z351 u103 103),Z4442,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1497 93),Z5306,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u120 Z3305 120),(R Z6801 u68 68),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z906,(R (R Z4627 u39 39) u103 103),Z906,Z906⟩,⟨(R Z1788 u39 39),Z5411,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z5978 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3521,Z6963,Z3521,Z3521⟩⟩,⟨⟨Z1101,Z4804,Z1101,Z1101⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5513 u39 39) u103 103),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2887 120),(R Z6274 u75 75),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3762,(R Z7514 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4202,(R Z7790 u64 64),(R u65 Z130 65)⟩,⟨Z1360,Z5219,Z1360,Z1360⟩,⟨(R Z2381 u78 78),(R (R Z5684 u39 39) u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3080,Z6660,Z3080,Z3080⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4490,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1531 93),Z5338,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z6840 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z953,Z4651,Z953,Z953⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R Z2760 u56 56),(R (R Z6026 u64 64) u68 68),(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3585,Z7082,Z3585,Z3585⟩⟩,⟨⟨Z1161,Z4826,Z1161,Z1161⟩,⟨Z2136,Z5553,Z2136,Z2136⟩,⟨Z2962,(R Z6406 u92 92),Z2962,Z2962⟩,⟨Z3813,(R Z7545 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4288,(R Z7842 u64 64),(R u14 Z249 14)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5245,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5714,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R Z3180 u64 64),(R Z6711 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5361,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3420,(R (R Z6862 u64 64) u68 68),Z3420,Z3420⟩⟩,⟨⟨Z986,Z4700,Z986,Z986⟩,⟨(R u109 Z1906 109),Z5461,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6092,Z2785,Z2785⟩,⟨Z3633,Z7165,Z3633,Z3633⟩⟩,⟨⟨(R u88 Z1228 88),Z4848,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2217 108),Z5596,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2991,(R Z6502 u92 92),Z2991,Z2991⟩,⟨Z3861,Z7618,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26375 ok26375)
