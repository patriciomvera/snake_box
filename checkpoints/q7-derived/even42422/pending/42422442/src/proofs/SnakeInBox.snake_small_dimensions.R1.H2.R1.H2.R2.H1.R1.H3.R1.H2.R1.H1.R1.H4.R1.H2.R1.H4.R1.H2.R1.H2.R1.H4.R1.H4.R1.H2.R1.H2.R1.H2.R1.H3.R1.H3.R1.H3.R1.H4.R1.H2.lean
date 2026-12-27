import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s25654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 1360147564766552102) (lf 139646432772120) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8707854109071898083468) (lf 129752775114860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 828759099599945766) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 117653516083224) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 1080987063388209176) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 1062940781927301158) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086115580952630) (lf 9076897092324469669996) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3825410071) (lf 109962102112296) (lf 3825410071) (lf 3825410071)) (node (lf 1400987) (lf 7896107270340352737310) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 138005219770486) (lf 17114587351) (lf 17114587351)) (lf 8657969217)) (node (node (lf 1026919682161262724) (lf 963880277192015939) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 8265105211006091182126) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 8707538824106122330132) (lf 16577798375) (lf 16577798375)) (lf 3506487))) (node (node (node (lf 1335435) (lf 3309943) (lf 1335435) (lf 1335435)) (node (lf 105564995961004) (lf 918829986595848216) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065159822) (lf 1130531059751780372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192074449) (lf 1044936280431722552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 1008892084880736284) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 138004279984232) (lf 1843401) (lf 1843401)) (lf 16577896633)) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 819754091852234792) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 1130538762373087342) (lf 827459) (lf 827459)) (lf 3293443)) (node (node (lf 57727112241189) (lf 1080981565829988419) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 7896107283534492270646) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 9076861015148939018260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 900819985864507416) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1130537656955863062) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 1044949475108126776) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516339626131) (lf 1144003926019784732) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 8855301932278463594524) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (lf 1153056760913526968)) (node (node (lf 4362330137) (lf 954862082686738484) (lf 4362330137) (lf 4362330137)) (node (lf 12819292335) (lf 1080969471201902632) (lf 12819292335) (lf 12819292335)) (node (lf 1597603) (lf 114360350507046) (lf 1597603) (lf 1597603)) (lf 3440925)) (node (node (lf 15772016811) (lf 810733698323546136) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 9371954901322555981888) (lf 15638077641) (lf 15638077641)) (node (lf 7315742765) (lf 9076861016248450646038) (lf 7315742765) (lf 7315742765)) (lf 3424597))) (node (node (node (lf 335897) (lf 107214061027352) (lf 335897) (lf 335897)) (node (lf 134702591025301) (lf 963880277192015896) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832804037) (lf 1130531060825522212) (lf 14832804037) (lf 14832804037)) (node (lf 16443662549) (lf 1044949476047650886) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 7379472335485979164702) (lf 516123) (lf 516123)) (node (lf 761885) (lf 1153029267149291588) (lf 761885) (lf 761885)) (lf 14093889002893308837950)) (node (node (lf 352291) (lf 918839888039215168) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 114360216305700) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 103915728511117) (lf 900806791724777496) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 11812429964) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994217999302828) (lf 1153018272636993572) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 131403519221927) (lf 864785690750451736) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988999) (lf 138005085012084) (lf 14966988999) (lf 14966988999)) (node (lf 1974385) (lf 936849888703348774) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 123158389325848) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 6346391615862070296604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 1130537658029604902) (lf 16577650887) (lf 16577650887)) (lf 17114783975)) (node (node (lf 466969) (lf 112161125400616) (lf 466969) (lf 466969)) (node (lf 4362575917) (lf 8265060166213724373022) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1130534363923857512) (lf 17114587295) (lf 17114587295)) (lf 17249067233)) (node (node (lf 56628540203047) (lf 963882476215304259) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 9371765743541136310324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 9002758786880050085908) (lf 16040911047) (lf 16040911047)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281685164) (lf 1080959575597105176) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101206733) (lf 1130537656821645332) (lf 15101206733) (lf 15101206733)) (node (lf 132507191877809) (lf 1044943977013116998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 864776894858919964) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7895990175650529263644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 138004682637422) (lf 761931) (lf 761931)) (lf 16577798329)) (node (node (lf 10551960982613777399830) (lf 1008900880973979692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 963869282075574312) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1153059509691744372) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 3825541157) (lf 1080987066810892384) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 8855446061760190873654) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 8707610882799672016918) (lf 15638257865) (lf 15638257865)) (lf 3227975))) (node (node (node (lf 188423) (lf 131954482479139) (lf 188423) (lf 188423)) (node (lf 93089501971846011145191444) (lf 1008906378532012056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 747687708499165220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818463007429755056) (lf 9445777902016500924472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108525670533) (lf 774708756708950046) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617518104) (lf 8265060165114212745244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (lf 8658002029)) (node (node (lf 6510092319) (lf 1008905279020490804) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 963880277192015912) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 114362363772996) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 11068532865973856059428) (lf 918820090991050776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 8855446071655795523656) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 936839992964333604) (lf 7315497005) (lf 7315497005)) (lf 3359063))) (node (node (node (lf 9740205152083657146372) (lf 100060054863896) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 9002857885867424759972) (lf 954875276826345496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 1130534359360454692) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 1153035867104739398) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 1080953531370700830) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 7084360459103108497438) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1062958374113345606) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334)) (node (node (lf 1400995) (lf 963875879145463872) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 101166882078776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457325)) (node (node (lf 6936768500368374268044) (lf 1008893184392282136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 16846028940) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 936856485638996004) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 963864884028997656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730767) (lf 698140415546802196) (lf 16040730767) (lf 16040730767)) (node (lf 70926084186217) (lf 9002893904764476096550) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 96217938911371) (lf 139646432731160) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957911) (lf 7895918118056491204636) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 138001058758712) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 1302683) (lf 117653516083240) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 9371954882630858309662) (lf 499765) (lf 499765)) (node (lf 17248821471) (lf 1153059508886437992) (lf 17248821471) (lf 17248821471)) (lf 141304358772929)) (node (node (lf 127005875364007) (lf 1080976068271767619) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 8855337974269622157364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 936849887495389204) (lf 15503777959) (lf 15503777959)) (lf 3440955))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 16308936883) (lf 900818886352863256) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 1130494776001740822) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 1108015262517346412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765570287955020955674) (lf 138005219508342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 17248985273)) (node (node (lf 999903581552459926) (lf 878307492130979886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 900819985864507432) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 747678911399510036) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1400875) (lf 1144037463741677664) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 8855337980866691924032) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1107982275423682582) (lf 1925227) (lf 1925227)) (lf 3408201))) (node (node (node (lf 4764917767) (lf 89620801110040) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593222676) (lf 918839882200645656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544200348022960848916) (lf 828752501791981604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 8707755023276515573828) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248530) (lf 819741998096760862) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 8855401011470265925660) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 138002669535300) (lf 1810525) (lf 1810525)) (lf 1711438234930348092)) (node (node (lf 532509) (lf 954863182198366262) (lf 532509) (lf 532509)) (node (lf 11806492703664705601592) (lf 1008918473160097832) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 134154378379380) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 97318390292645) (lf 1080949679992307736) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 8855446073854818779212) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 882802294994272292) (lf 132507057823949) (lf 132507057823949)) (lf 3539287))) (node (node (node (lf 11476787339) (lf 109962102112280) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 1144026463994478616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 138000521805862) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 1108013065641574504) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 1144001175226966046) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 7379517371482252951582) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1107994367903711259) (lf 8523620447) (lf 8523620447)) (lf 9408965512754617893054)) (node (node (lf 88255274378863047984037892) (lf 1080969474624847936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 891820487888912452) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 8707709974640019669132) (lf 98959536488472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 138004682342510) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1062963872275464228) (lf 16175194343) (lf 16175194343)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3211639) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 810743593928343576) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 1130504671472320532) (lf 16040648847) (lf 16040648847)) (node (lf 132507192107241) (lf 9445777892120896274470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 734173611149213724) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 810733698323644444) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 138001998282822) (lf 1843415) (lf 1843415)) (lf 9372058511608756486326)) (node (node (lf 10478164998020038606868) (lf 131954482479144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1008900880973791272) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1108015261108060268) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141303419248833)) (node (node (lf 1035927981061849222) (lf 963886874261880899) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430052551) (lf 8855446060660679245876) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 936857584076898324) (lf 62129453998121) (lf 62129453998121)) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1008905279020367896) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 138002669158422) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 936856486981173304) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 8855256896282189807644) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (lf 2105577)) (node (node (lf 253981) (lf 1080959579020197934) (lf 253981) (lf 253981)) (node (lf 12953575607) (lf 1080963973643681832) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1098959682335047700) (lf 1925315) (lf 1925315)) (lf 3293463)) (node (node (lf 11745468587) (lf 711654505045000216) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 8265096213702441074752) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 936856484699471894) (lf 16040943787) (lf 16040943787)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 13086556184) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 1080969471201902616) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 1130512369127571492) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852679221) (lf 1153035866970521668) (lf 7852679221) (lf 7852679221))) (node (node (lf 1237015) (lf 918823944785068062) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 819741997224230942) (lf 499755) (lf 499755)) (node (lf 761941) (lf 1130534361507938372) (lf 761941) (lf 761941)) (lf 70927023792239)) (node (node (lf 6510092313) (lf 1144014371850010678) (lf 6510092313) (lf 6510092313)) (node (lf 141300197728433) (lf 1080981565829988392) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443580645) (lf 1153051256375214188) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 130303739125901) (lf 783713199668314136) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495254456089550922) (lf 138004279394331) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1080994218402152620) (lf 1062946280089419812) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3318163))) (node (node (node (lf 112710479093899) (lf 112163272884248) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 1144030862041055256) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1130512369261789222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086116386390102) (lf 1153051260938616940) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870386419851398) (lf 95668450738216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 8265006123018195828766) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 129756331991148) (lf 1843423) (lf 1843423)) (lf 8658083905)) (node (node (lf 125906229436549) (lf 1144021520621748288) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1153051256509431916) (lf 7986798663) (lf 7986798663)) (lf 3473717)) (node (node (lf 1360121175480811558) (lf 112155286634520) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 8117504253868195217548) (lf 16845766798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 1153035864823037988) (lf 16175194287) (lf 16175194287)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 97318524510375) (lf 783720896249823256) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415751) (lf 138004548141164) (lf 14027415751) (lf 14027415751)) (node (lf 140203773452463) (lf 1044931881714122790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 117660831105048) (lf 112711552966797) (lf 112711552966797)) (node (lf 93694038668630720082395158) (lf 1144037459110920216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 1130533259983028262) (lf 14430134423) (lf 14430134423)) (node (lf 17114783987) (lf 9445840980998586548332) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410071) (lf 109955995164712) (lf 3825410071) (lf 3825410071)) (node (lf 2056363) (lf 8265042151815214858270) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 140754334384256) (lf 14967038111) (lf 14967038111)) (lf 8657838145)) (node (node (lf 8412526040113556504708) (lf 1080973869248479267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 9371954891426951331886) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 792723704303091732) (lf 15638257863) (lf 15638257863)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 131953275027628) (lf 954858784151683096) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071978771065127054) (lf 1062934734143586324) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074417) (lf 1107986675215024184) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1080949679992406044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159665344712) (lf 129754184507500) (lf 123159665344712) (lf 123159665344712)) (lf 2105591)) (node (node (lf 990895282651873420) (lf 900827139401121836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 864790088797028392) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1153059509289091182) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 3825541159) (lf 1080981571400237142) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 8265060179407863906358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 792723704437309462) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 918834384642424856) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130538756467507222) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 1062963873617641528) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117108525670547) (lf 1144000075715338268) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953443865) (lf 9371810766343270563868) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 1071957876786708536) (lf 1826971) (lf 1826971)) (lf 2089211)) (node (node (lf 6509813785) (lf 954870335466537012) (lf 6509813785) (lf 6509813785)) (node (lf 12819292319) (lf 1144019866924613672) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 13960085644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 8633859947400709554314) (lf 819740897712504856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 9372026958916594040896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194637) (lf 9445795897723312766998) (lf 7584194637) (lf 7584194637)) (lf 3473749))) (node (node (node (lf 598041) (lf 98966985670680) (lf 598041) (lf 598041)) (node (lf 103915996881045) (lf 1008916274136809496) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 1062939682415673380) (lf 14832803989) (lf 14832803989)) (node (lf 16443662517) (lf 1062963874557165638) (lf 16443662517) (lf 16443662517))) (node (node (lf 84022336846697872777953286) (lf 1008895937332641822) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1153059506470518852) (lf 15101305045) (lf 15101305045)) (lf 14093889002892771967038)) (node (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 8264952087519248678956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 1044925283033743396) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 130304007577741) (lf 918821190502694936) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 16845766796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 936849888569131044) (lf 1957999) (lf 1957999)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 900814488306286616) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 138005219229814) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 8560118003799113007142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828892453707914) (lf 131952334995480) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407757334) (lf 6420178592157042720796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 1130538757541249062) (lf 14430036119) (lf 14430036119)) (lf 17114783959)) (node (node (lf 237595) (lf 112163272884264) (lf 237595) (lf 237595)) (node (lf 532541) (lf 8265096195010743402526) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297)) (lf 17249067201)) (node (node (lf 88859811084653856798556166) (lf 1008918477656555596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 8265006135112823734324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 828759098391986196) (lf 16040911015) (lf 16040911015)) (lf 3309881))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1144009971319816216) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 1130538756333289492) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347177) (lf 129756332163180) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 134152231018612) (lf 778315) (lf 778315)) (lf 2023609)) (node (node (lf 105014031999119) (lf 1008913530458210348) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 1008905279020367912) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1153059509825962102) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 57728185999397) (lf 1080987068958376032) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028807) (lf 9371954895824997842998) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 828759098526203926) (lf 16175145189) (lf 16175145189)) (lf 3260743))) (node (node (node (lf 319495) (lf 89620666875928) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337380) (lf 1080963973643681816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1130494776941264932) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 9076861034940148318264) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 783715955963707422) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511056563710483300376) (lf 7896161312436369653788) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056395) (lf 1153059505665212472) (lf 2056395) (lf 2056395)) (lf 7852630109)) (node (node (lf 237593) (lf 864791194952532022) (lf 237593) (lf 237593)) (node (lf 17114325151) (lf 1008916274136809512) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 114362497990726) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 1351139264859291684) (lf 954848888546885656) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1925323) (lf 9371954905720602493000) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 8560036937906308562980) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408215))) (node (node (node (lf 1138699) (lf 105564055535640) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 963882476215304216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1130537657895387172) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 8707908146763358076998) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 1080950779504255006) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1130533262130511942) (lf 14832803997) (lf 14832803997)) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 13960085646) (lf 1892455) (lf 1892455)) (lf 3506477)) (node (node (lf 8707709976289488486564) (lf 1080950779503951896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 138004279689320) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 9002893903664964468772) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 1008900880973791256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13624729743) (lf 1130493676355878932) (lf 13624729743) (lf 13624729743)) (node (lf 1657395039200723052) (lf 936857585284857894) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10671480971) (lf 139648916504600) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669491) (lf 8264852999531353325596) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 107763951951940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310421687)) (node (node (lf 1269907) (lf 123156241842216) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 9372026940224896368670) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 1130534364192292972) (lf 15101305041) (lf 15101305041)) (lf 17248952545)) (node (node (lf 819750800901554310) (lf 1080976073842098252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8707691946493453205524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473723))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 918833285130780696) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 96767426347030) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347121) (lf 1153051258791133292) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 29139004465171) (lf 963856087936163868) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 8855247889082935050268) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 140749300785280) (lf 1827037) (lf 1827037)) (lf 2007273)) (node (node (lf 999903581552459918) (lf 918829992434565166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 954863182198259752) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 828743704692326420) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 3154485291) (lf 1144046255204073507) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 9371846814931498893376) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 7231952421693516349462) (lf 7449976939) (lf 7449976939)) (lf 3375437))) (node (node (node (lf 4765048839) (lf 86865915133976) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 954868679756480536) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 1130504672546062372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 1044949475913433156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 864780749256523806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741)) (lf 1711438234393477180)) (node (node (lf 794653) (lf 1008906383028650038) (lf 794653) (lf 794653)) (node (lf 106115691389105) (lf 1144026463994478632) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 140751448146048) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 97318390292621) (lf 1144000075715018776) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153092) (lf 8855446078252865290324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057823917) (lf 891809494249029668) (lf 132507057823917) (lf 132507057823917)) (lf 3359067))) (node (node (node (lf 13624270987) (lf 109964249595928) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 963886874261880856) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 828753601303609382) (lf 65426781003847) (lf 65426781003847)) (node (lf 65428660084791) (lf 1153049061915361384) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963857191810515078) (lf 94560953106467) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1130538759688732742) (lf 8523604055) (lf 8523604055)) (lf 2105473)) (node (node (lf 88255274414891845003001860) (lf 1080969471201927232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 114362363789380) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 8707709976289488437388) (lf 100059182333976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 140754333827200) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 1071971071530221604) (lf 132507192058031) (lf 132507192058031)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3228023) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 819750793317302296) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 1130511268542185492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363565) (lf 9076861025044543668262) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745222791) (lf 711654507528044572) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 864776894657396764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761481) (lf 13960085659) (lf 1761481) (lf 1761481)) (lf 17249001717)) (node (node (lf 121506572181645) (lf 139648916504616) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 864786790262095912) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1130538762238869612) (lf 843877) (lf 843877)) (lf 1157564758318907584)) (node (node (lf 8486322024707295297670) (lf 1008922871206674499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 9372026952319524274228) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 8707754996888236507156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579237) (lf 1080962874132037656) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1130531059885998102) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 8707746009480191049784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29139004465157) (lf 1080953531236483100) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772715033) (lf 7379562406379015110684) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 138002669436984) (lf 1810587) (lf 1810587)) (lf 17248886969)) (node (node (lf 4362330141) (lf 1144009973803499566) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 900825483422728232) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 96768030244900) (lf 1925283) (lf 1925283)) (lf 3326231)) (node (node (lf 11611234443) (lf 85764591550488) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 8855401031261475225664) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 8707745990788493377558) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 94568939094040) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 1144019866924613656) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 114360216412196) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 8707908145663846449220) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650343447) (lf 918821190502998046) (lf 30238650343447) (lf 30238650343447)) (node (lf 499739) (lf 864777994169024542) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 1130537660042870852) (lf 6241820701) (lf 6241820701)) (lf 69826975227999)) (node (node (lf 794689) (lf 1144014369366499382) (lf 794689) (lf 794689)) (node (lf 141300197695665) (lf 1080987063388209192) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 747687707626749988) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 103915728511141) (lf 810734797835190296) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153092) (lf 138004547862555) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855504637150434525356) (lf 1071953479344177188) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375457))) (node (node (node (lf 112711552835723) (lf 116559171977240) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239992635415) (lf 1008923970718318616) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 138002669289510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798732086116386390070) (lf 9076861061328427384936) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551422750854) (lf 105564055535656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 8855301933377975222302) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 138004548681836) (lf 17114603743) (lf 17114603743)) (lf 70927023743073)) (node (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 8265006131814288850990) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1153052356021059694) (lf 7986798631) (lf 7986798631)) (lf 3506485)) (node (node (lf 11142328850567594852390) (lf 117653515862040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 138001863786564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 9445777891021384646692) (lf 17114718443) (lf 17114718443)) (lf 3260781))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (node (lf 105015240155303) (lf 810742494416699416) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730827) (lf 130852286742638) (lf 16040730827) (lf 16040730827)) (node (lf 17114718383) (lf 1107982276497424422) (lf 17114718383) (lf 17114718383))) (node (node (lf 774704907278172292) (lf 123156241842200) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855654) (lf 1144046255204073496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 1071947981182058534) (lf 14967038151) (lf 14967038151)) (lf 16577880279)) (node (node (lf 204821) (lf 109964249595944) (lf 204821) (lf 204821)) (node (lf 2056347) (lf 8855337962174994251806) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 1062977065811017832) (lf 2089183) (lf 2089183)) (lf 14167680482237615964224)) (node (node (lf 30239724216359) (lf 1080973874818842696) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 936838892378947604) (lf 15638257831) (lf 15638257831)) (lf 3178809))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1080969475564880044) (lf 963865983540641816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770662473870) (lf 1130533258775068692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363537) (lf 1153022671488811064) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7379472334386467536924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 138004548419692) (lf 778333) (lf 778333)) (lf 17249001657)) (node (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 900818886352863272) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130538762775740532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251)) (node (node (lf 57728185999399) (lf 1144031961552699459) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 936838892513165334) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162439))) (node (node (node (lf 882795696851353733) (lf 3539327) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 64325255864341) (lf 954863182198259736) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1153059503383511062) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 1098992670636671032) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511056563710617616424) (lf 8265042150715703230492) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 532511) (lf 963869282075697204) (lf 532511) (lf 532511)) (node (lf 17114325175) (lf 918844280247222312) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 114361558466616) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 1417261) (lf 864776894657298456) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 792724804888477732) (lf 7584194605) (lf 7584194605)) (lf 3490133))) (node (node (node (lf 598057) (lf 98960543219736) (lf 598057) (lf 598057)) (node (lf 134702322458773) (lf 1080973869248479256) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 1130533259848810532) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 1098992671576195142) (lf 16443547861) (lf 16443547861))) (node (node (lf 84023517546404981246148614) (lf 1008893184392585246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417819) (lf 7379481342685233922078) (lf 417819) (lf 417819)) (node (lf 15101305037) (lf 138002669551686) (lf 15101305037) (lf 15101305037)) (lf 14093884494345342271550)) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 7379562415175108132908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 828753600431194150) (lf 16443547813) (lf 16443547813)) (lf 3375405)) (node (node (lf 103915460010125) (lf 954849988058529816) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 138001058463800) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 8560118002699601379364) (lf 69826572574827) (lf 69826572574827)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 918828887084204056) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027382927) (lf 140747891392640) (lf 14027382927) (lf 14027382927)) (node (lf 70926084202605) (lf 8707691956389057855526) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7527046286980775231620) (lf 131948912074776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730988573316399126) (lf 7084261378811794538524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1153059504457252902) (lf 118211661586583) (lf 118211661586583)) (lf 17114783927)) (node (node (lf 253979) (lf 116559171977256) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 1585337444088922204) (lf 1130538761970434152) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358904033)) (node (node (lf 88859811120682653817520134) (lf 1008918473160097859) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8855301945472603127860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 7231952420594004721684) (lf 16577781959) (lf 16577781959)) (lf 3359035))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 12282405043) (lf 819754091852234776) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 1153006726691160084) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 140751448440960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 918820090991370268) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 138005085290612) (lf 778267) (lf 778267)) (lf 17248985321)) (node (node (lf 855771350710796430) (lf 1080971124496269356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 1144013269854748712) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 11812323468) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 7046766629) (lf 1144037461594194016) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 7527172407557188288576) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 882802294054748182) (lf 16175145161) (lf 16175145161)) (lf 3293511))) (node (node (node (lf 581639) (lf 85766403489816) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337364) (lf 1144014369366392856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 96768030367780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9445804923614265196600) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 810734798842003486) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 8265096193911231774748) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 891820488761327684) (lf 1663131) (lf 1663131)) (lf 7852630077)) (node (node (lf 4362313753) (lf 864791188510081078) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 1080973869248479272) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 127557308612712) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 1351139265865949226) (lf 963856087935844376) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1663115) (lf 9372026963314640552008) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 9445480653445977653284) (lf 132507057873101) (lf 132507057873101)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 105557613084696) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 1008918473160097816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130538757407031332) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9076861042636729712710) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 1080971123556745246) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 1008911876090257472) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 127555161145448) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 8707655931444491223180) (lf 1144001175226662936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 129752775098476) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194347) (lf 936857585150640164) (lf 16175194347) (lf 16175194347)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651726) (lf 1080958476085461016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040681615) (lf 96767426330644) (lf 16040681615) (lf 16040681615)) (node (lf 1657395039200723048) (lf 1153035864957255718) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222795) (lf 139646432993304) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 8855148809891132719132) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150857) (lf 138001864065092) (lf 14430150857) (lf 14430150857)) (lf 140204310323383)) (node (node (lf 1269899) (lf 123158389325864) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 900814488306286632) (lf 499757) (lf 499757)) (node (lf 17248821469) (lf 1099008061853302892) (lf 17248821469) (lf 17248821469)) (lf 17248952513)) (node (node (lf 1035927981531652258) (lf 1144026466477916236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 8265096207105371308084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 936856484565254164) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 954862082686615576) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 138000521674774) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 1153052358302761070) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004497941) (lf 1008895937198424092) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 7896026204447548293148) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 140754334122112) (lf 1810643) (lf 1810643)) (lf 16443580601)) (node (node (lf 8191210140077751713934) (lf 1008901984982138926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 963870381587218472) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 114359142547476) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 3154468875) (lf 1144046257687216240) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 7305739397988488773654) (lf 7449960523) (lf 7449960523)) (lf 3391821))) (node (node (node (lf 10134610055) (lf 107212987154456) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 963875879145439256) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 1130511269615927332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1062963874422947908) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 864777994370547742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565532897460) (lf 8855446047466539712540) (lf 105565532897460) (lf 105565532897460)) (node (lf 794717) (lf 1062957274601717828) (lf 794717) (lf 794717)) (lf 1711431637323710524)) (node (node (lf 532505) (lf 1080963977066709046) (lf 532505) (lf 532505)) (node (lf 141300197744817) (lf 1008922871206674472) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 1062977064804384872) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 130304007577771) (lf 86864103194648) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495245658989871172) (lf 9372026969911710318676) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 132507057627309) (lf 114361021792292) (lf 132507057627309) (lf 132507057627309)) (lf 3391835))) (node (node (node (lf 7453250302387237781643) (lf 112161125400600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1008922871206674456) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 1099008065410072684) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870386419851410) (lf 94568939094056) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 8855256897381701435422) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1153059506604736582) (lf 6376054815) (lf 6376054815)) (lf 8658083953)) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 129756331884652) (lf 7986864231) (lf 7986864231)) (lf 3506479)) (node (node (lf 1433647) (lf 105557411561496) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 137999850520614) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 1098992669294493732) (lf 17114734831) (lf 17114734831)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 132504104607919) (lf 864786790262095896) (lf 132504104607919) (lf 132504104607919)) (node (lf 999913480043151502) (lf 1130512368053829652) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192107185) (lf 9445804913718660546598) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745353871) (lf 878288799225069596) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 900805692213231644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843413) (lf 16846028976) (lf 1843413) (lf 1843413)) (lf 16577896681)) (node (node (lf 846763051944411276) (lf 139651063988264) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 900815587817930792) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 1153059509154873452) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 31338833174565) (lf 1144030862041055299) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 8707908119275567382548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579221) (lf 1144013269854748696) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 1130533258909286422) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 936857586492817464) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801187861) (lf 1080949679992627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 7896071240443822080028) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 1044936279022436408) (lf 1827027) (lf 1827027)) (lf 2105529)) (node (node (lf 6509813789) (lf 864790088998453300) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 918839882200645672) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 828752500785348644) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 15772000427) (lf 774704900767711256) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 9371909865326282195008) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1044949472826425366) (lf 1941613) (lf 1941613)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 94562496643096) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 918844280247222296) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 138002669273124) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 9076861041537218084932) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836387863) (lf 954849988058832926) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 900806791724859422) (lf 516147) (lf 516147)) (node (lf 761933) (lf 1107993268392067099) (lf 761933) (lf 761933)) (lf 69826975227967)) (node (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 1144037459110920232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 96768030261284) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 97318390243469) (lf 819741997224149016) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254456089550916) (lf 10403037324) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1080994218401956012) (lf 1098975077108449316) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408225))) (node (node (node (lf 95118293049477) (lf 116553870237720) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258023) (lf 1080981565829988376) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419007622332438) (lf 1044926383417786406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13798732086116386258998) (lf 9076870070726705397868) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1677910037) (lf 107215269134376) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 9371810767442782191646) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 138004682899566) (lf 15101321375) (lf 15101321375)) (lf 70927023743041)) (node (node (lf 1026919682631049378) (lf 954873083104755784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 6789077440436839301140) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 1360147563759878182) (lf 123151745089560) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8707854109071898132620) (lf 138001998004294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 9076861023945032040484) (lf 140203773485231) (lf 140203773485231)) (lf 3162479))))) (node (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 819749693805658136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 138004682358894) (lf 14027415695) (lf 14027415695)) (node (lf 9372026984762366017710) (lf 1153018272771211302) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918820095354028164) (lf 123151745310744) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 711654505716105244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1130534359494672422) (lf 14967038103) (lf 14967038103)) (lf 16577880247)) (node (node (lf 3825410069) (lf 112155286634531) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150015983770) (lf 9371846796239801221150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 1130533264412213352) (lf 1826975) (lf 1826975)) (lf 17249067249)) (node (node (lf 30239724199943) (lf 1144024269602144328) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 8264961099116549947444) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 9002749779680795328532) (lf 16577847527) (lf 16577847527)) (lf 3211577))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 131954281685166) (lf 1008901980485435416) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027432137) (lf 1130534358286712852) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363505) (lf 1044942877501489220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 130853696135278) (lf 761939) (lf 761939)) (lf 2023657)) (node (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 954862082686615592) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1153055655428358260) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 7046766631) (lf 1080987063388209187) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 9371909859828724056118) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 792724803948953622) (lf 16175145191) (lf 16175145191)) (lf 3211591))) (node (node (node (lf 1105927) (lf 3244417) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 963870381587218456) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 747687700647411739) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464106941382832) (lf 8707908139066776682552) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 99516339626117) (lf 89620801191966) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 7896125283639350624284) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 794655) (lf 1008905283517022260) (lf 794655) (lf 794655)) (node (lf 12819226783) (lf 954873077803057192) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1071957875780075576) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 1351112876580225060) (lf 900805692213133336) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1679563) (lf 8855392028460266979400) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 6789149506826970382372) (lf 62129722466349) (lf 62129722466349)) (lf 3539285))) (node (node (node (lf 4899282969) (lf 100066497314840) (lf 4899282969) (lf 4899282969)) (node (lf 6936804533563976614036) (lf 1144024264971190296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 1071946881670430756) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 1107999870830952518) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546408279848181766) (lf 1008913529518686238) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455200006170) (lf 8264925058224903012382) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 1130531063107223622) (lf 15101304989) (lf 15101304989)) (lf 141304358887647)) (node (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 7896071249239915102252) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 1153012773602459686) (lf 15369543845) (lf 15369543845)) (lf 3391789)) (node (node (lf 130303739076749) (lf 963857187447488536) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 138001997987910) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 8707691955289546227748) (lf 69826572574767) (lf 69826572574767)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 954857684640038936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845521) (lf 140754333843584) (lf 16040845521) (lf 16040845521)) (node (lf 70926084202601) (lf 9445561719338782097446) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 918828892453707908) (lf 131954482479128) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107957927) (lf 7379409283991684235292) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 101166882185272) (lf 135804116164759) (lf 135804116164759)) (lf 16577781943)) (node (node (lf 1286299) (lf 116561319460904) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 8855446048566051340318) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 1153049058358591592) (lf 15101321425) (lf 15101321425)) (lf 141304358904001)) (node (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7305739396888977145876) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 12148170899) (lf 864790088797028376) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 1153059503249293332) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 1153049059767877736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 135251742646390) (lf 680011) (lf 680011)) (lf 2105589)) (node (node (lf 999886538786652302) (lf 864786796906020910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 864791188308672552) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 129751902683244) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 7046897705) (lf 1144037459110920259) (lf 7046897705) (lf 7046897705)) (node (lf 1477237857281687620) (lf 8265042170506912530496) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1080992019110461640) (lf 1062946279149895702) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 107212852920344) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025196665124454420) (lf 900825483422728216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879364) (lf 138000521789476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 936857587298123844) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 819744752982736926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639157) (lf 8265105201110486532124) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711438234930479196)) (node (node (lf 6509797401) (lf 918834384642531382) (lf 6509797401) (lf 6509797401)) (node (lf 8657575993) (lf 1144024264971190312) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 129756331868268) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 1351139265865949220) (lf 1008892084880637976) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 828759099465728036) (lf 132507057873069) (lf 132507057873069)) (lf 3490135))) (node (node (node (lf 13624254603) (lf 107215269134360) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 1080976068271767576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1153059504323035172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260759) (lf 1062977069367787624) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 1144003926154002462) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8855247890182446678046) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130537660177088582) (lf 6510338135) (lf 6510338135)) (lf 9445881521099197104318)) (node (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1044936278150021176) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 8707709976289488486540) (lf 95660598951960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 138004548124780) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 1044949473765949476) (lf 132507192090799) (lf 132507192090799)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3162487) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1144008871808172056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 138000521658388) (lf 14966907023) (lf 14966907023)) (node (lf 1657395039200706664) (lf 8707908129171172032550) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 96217938911367) (lf 139651063988248) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 774704900767809564) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761493) (lf 108863463579718) (lf 1761493) (lf 1761493)) (lf 140204310192311)) (node (node (lf 1286173) (lf 131948911853603) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 918828887084204072) (lf 499741) (lf 499741)) (node (lf 17248821457) (lf 1130537662727225452) (lf 17248821457) (lf 17248821457)) (lf 17248821441)) (node (node (lf 1035923583015338118) (lf 1144026463994478659) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9371900851529957670964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 8707745989688981749780) (lf 57731273269289) (lf 57731273269289)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 963869282075574296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 1130504671606538262) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 1153056756349272182) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190542357) (lf 1008892084880957468) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 8264961085922410414108) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (lf 2007225)) (node (node (lf 2080612377) (lf 1008913530592428078) (lf 2080612377) (lf 2080612377)) (node (lf 8523341855) (lf 1008906378532012072) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1044916486806503444) (lf 1990891) (lf 1990891)) (lf 3277079)) (node (node (lf 7181033515) (lf 1144046259834699888) (lf 7181033515) (lf 7181033515)) (node (lf 14027399367) (lf 8265060184905422045248) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 936849887629606934) (lf 16040960235) (lf 16040960235)) (lf 3440973))) (node (node (node (lf 11208351879) (lf 10939072536) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 1008911876090232856) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 891802896575283236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679253) (lf 1098992671441977412) (lf 7852679253) (lf 7852679253))) (node (node (lf 954862087519248516) (lf 878307491057238046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516157) (lf 9371954881531346681884) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 794649) (lf 1080963973643788342) (lf 794649) (lf 794649)) (node (lf 106115557171377) (lf 1008923970718318632) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 1108015260101427308) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 95119232770189) (lf 774706000279355416) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254455082893380) (lf 9372026976508780085344) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1080994218402152652) (lf 1044931881579905060) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473755))) (node (node (node (lf 95118293049483) (lf 112155286855704) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 1080980466318344216) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 1130511269750145062) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975031351) (lf 1108015264664830060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 107213926793256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 7379562407478526738462) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 138004280246376) (lf 8523603999) (lf 8523603999)) (lf 8658083937)) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1108015260235645036) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 61026049810471) (lf 109955994943512) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 11812429966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735727) (lf 1107999868549251108) (lf 140203907735727) (lf 140203907735727)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 132504104607917) (lf 900815587817930776) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074081079438) (lf 138002669142036) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419363561) (lf 891813893100847160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206178758790) (lf 89620666974236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 918820090991149084) (lf 135801968418967) (lf 135801968418967)) (node (lf 1745097) (lf 127555161251944) (lf 1745097) (lf 1745097)) (lf 2023669)) (node (node (lf 990878240020267148) (lf 864785690951942188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 1008901980485435432) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1130537662861443182) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 2751782949) (lf 1008923970718318659) (lf 2751782949) (lf 2751782949)) (node (lf 15503909063) (lf 8855301946572114755638) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 9003056024455457079316) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412501) (lf 864791188308672536) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 1130534358420930582) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014928) (lf 8707755016679445807160) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 83418980840614172431630340) (lf 1080971123422527516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 8265006121918684200988) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (lf 1908921)) (node (node (lf 253977) (lf 900827139937992756) (lf 253977) (lf 253977)) (node (lf 17114341567) (lf 1008911876090232872) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 114360216289316) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 11745452171) (lf 783712100156669976) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8855446067257749012544) (lf 15638012101) (lf 15638012101)) (node (lf 7315742797) (lf 1062963871335940118) (lf 7315742797) (lf 7315742797)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 95668450738200) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 954873077803057176) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1044925283906158628) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 9445795923012080205892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 1008893184392364062) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1130538759554515012) (lf 6241755165) (lf 6241755165)) (lf 14093889002893308969022)) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 9445602264933595545776) (lf 1144046255204073512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 828752500919566372) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 130304007577765) (lf 864777994168942616) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 137998642544660) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 1107982276363206692) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3440993))) (node (node (node (lf 112710479093893) (lf 116561319460888) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 1144031961552699416) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134471) (lf 1130531060959739942) (lf 14430134471) (lf 14430134471)) (node (lf 13798700558169410289718) (lf 9445804952201567518828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 204823) (lf 109955994943523) (lf 204823) (lf 204823)) (node (lf 2056371) (lf 7822320294045380313118) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 138005085552756) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 1026915284114751620) (lf 954873077803057219) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 936831195797438484) (lf 16040927463) (lf 16040927463)) (lf 3473719)) (node (node (lf 1360147564766552106) (lf 131948911853592) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 8707854107422429315212) (lf 138004279705704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 9445795905419894161444) (lf 16040943791) (lf 16040943791)) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p25654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac6b080591bd9384e0238d6100ae01646e48e131bda069c7bc4fc1869614242544fbf84ea09147948fa09f7b003400e85631f7711941c741e183c2074c18344698f421e9a130c46904c2034a7dcc00d002e151c6f8854b03c637a41f98088890f151c2d04483890e120c2674fb78b423ed679b87ea9d370dc474d40038092039400180689f670a047d04fb1874a0ecc2d0854b1bd13ebe0178d3e9f5b15e423a83969f573e3402687f31f5301a4155c7d90e610aa615482f305553cae0ae8f2a9f43057c7d045a382be09dc0d2818d1e8e168a7d3c53d0a623e9624583a29f4700340794fa18ae6013c0c642718d161a3407a426d84e20bac1364ed580be3b527cfc4311f3b13e428c46798a4a19e43f3882910313e6e28285f50dd13b761a48edc81f31c0c37c8b5c81eb03e400c80f49f33059401d817a85830b0415982bd147d3e5e1e3841c8bc3007c03c8e9e8bbb178429485dc9f2b13747908f938b9207347c8c8330ed320343b44f8f8846106c039809e9f1b15c42d04f8b8ace060a7c4c45f099d3e1e03680849f0b024c0144afb95f629640a289ea9f0717147464f819f0221ac0a288509f0304fc0aa88d295f704fc0aa8afa9eff02940794f7d8a4e14a43034f7b9ef604fc0ab8ae69ef7289c7b7c14713b13a5e74b81fe8ecf3dbc3b34f798b421c7638e87ea9c2715c42b98e129eef01b404f4f7589fe133a7b9c06d01113dc6509813f15c53dbe417883c9d6b044475a84ce8187030c7b24b0f961e2a040a389ea961f04fc0ab8b0e8337163c0cd4f1d9e3a052c4e8813913d53db625984b708353dae0ab886a8263141c0984f679e323d9a7b4c287107e1df6412877c9ecf2a4c4e7813913d12a4e09f814b15253d9627581209ec72be47b1815b028e277a7b1caf913d2051452b4af9827e055c0aa8af882670d1c0994123821e048a7b0c33b0c0d035e06b8f5f82b6055c0a989c4951b2a340aa814502a226e2546ca8d138a04e44ef4a8d827e052c5464f5d80da021a7adc115021e021a408c82910213d660b481bb00513d5e13b818c8f4b0cec1ae471d8e3a1e941ca4f558036150a7a9c57d072b0dac1ca4f5186d6014c1cb48139006204a7a7c041019d3d360b3858b0a853d2e056848308913d2627c841c9e8f3a643f54f45998e09046144f43889e3d0641887c1904a1f0279fc605013e107279ec5430d8a193c2674f3b86520d42367c4d50d9d0df61b4837c9e731d4c79bc8270f493cd609e89d89e6709dc5984f3182a2052c52c4d7d820a03fc0848d7c9823041407f8c109e5f017c20e464d8d8a1932796c3c707f1193632684ce9e5709042a6803302e53ca6163875b104e1e12793c0a5019d023e284834b0ddd022e045800f011d1a5e36185010d2e1bb2792c5ad086a1922790c3150b921b4a254c11102610f7627d8f2087af0f5c25483dc9e4713742e18e8c9e431b0c3888f1f867e1bba78ec9d1027e2a5278dc15702a61bfc4e84f1982ae054c0a389b89e2f3c5c5e086f5177d3c5e38086f917ad0d9e540870114ad035e06b89cf02a2295a06bc14b02aa2afa068c0d10022035a1b2c36705d20d921f0c041071501be03783e101113c5636186830dda12f43294f139d0e1f6a762c2191d893c461a486f09e1f156c1c44f0d8aba16ba0b8c54d02e13c2e0b381969e0f059c7834eef86e63bba784c1670b22065a783c29903313c1624483a29e0716140cc4eeb82ce16140cb44618cfe147c2d0400788c2133a000c00700023baa780c235060d3bfe11682a49dfb010406947878eaa1e1a774c10f1dd13bee05280f68de31b0c3784ef990061e2277bc16703253bd621e84ce9de7157c1f78388902b13a426747fd904e1ff2391c723102912362018409091a133a778c56700860e323aac8290ea927c615889f09ddf122c1db83a29ddb029c1834075822a01d2101c20504060c1a775c54b0b423b341bf4ee9899e0bc40924ee789ca0f1c21483f89dcb103420582149dc7059c0cd474589ce1d12770c09d04293b7e06480c3005104ce2838111013a04ca769c10f1da53b7636185050c0a1bba76dc1670b22066a76cc4e508660fe2768c10f1da11cd640187348ff320743fc4ed789ca0fe2423c81d108d1e8641487a09dab16440cc47c990761f223e7c82f0ecd1f363f187ce8e4b1c943e647818f9e1f8c3c04ed389da3b4618e81229d0b13b47424ecf8d861baa766c7a110521fb2765c5b70bb1202e40586129d931ddc412883090731ca441a480b907220ec40347278e4e202a755c3131d553b1e743882a9d8b0c6c1ae4ec38122029404b80289d830ab417d82169d7f01fc0914ebd82d205ac1834ebb837207ba39fc82f0e7d3ae63cc83509d6f025c0994eb5815a04c2759c37506ee133a758c43b08a53abe21d847a9d1702040ba81f08c2f3a2c30b4ead8b8a0732755c4e11d5317143694ea7845a3a960dc831f060d1e6641687989d4711242674ea182aa05444e34e9f8246047c19080d29d3b13843684e9b8ac60e3a74cc8270eb51e6e42283510e571cac3cd47e58e3a1f942924e978dc63a564208773901a1dca749c1ff100e1db641d876c9d2302940144e8f822204ca746c6130da63a2e404882d905e20b23a4c83b0e913a2642187518fc61d42743c83b10713a1608780830e8b0c8c09147298e521d12090c10f0241) (q (ReplayFast.packedGroup 6 0xa646e4815f0922063228dc19b090e0d3c6d2805d0002163414e8fd30eb5066e243834f1b4a01741b980090e661cc40cd87950fb237243fa876102be15cc0c6827301ee00442d08fb10a8a15242a58df51f7637a21bfc36906fd0d3e00080090a3637242b9834f1bee3ecc248c7630f2a1fd42d085490d6e37d21a7c34f090e1634248451b869e121c2c8849181fe1d6a1a7c00100121cc43ec8761033637247d986ab1bed066e39987950fea000424383730012059c02f859107463b5414d84908003121c1b980091bc6066c6fb856f0a36011c0258dc90b220e8c1d98fb11bd21fc400088030f1204240258dc90092369402384871baa35841038edb04e6059c1b982c91a7e3ddc03680e9005200e41a78d851bf211347d7451b8012378c0cd8df70ade121c28d85910b1237246f98f570b46183c3b18df90f2a1fd42d085491f5f1abc6fa419b9baa3ebc02580491b9236946b0820703353ebe243858d0a37146c084875b890e0dcc6ea800900d200c47d78de907663ee41d1451b890e0dcc6ea80090e66146c3ca8047009601243fa8dc91b4a35842c882070746066c248451b890e0dcc6ea80090e661cc43ca87d90fea1d8428d805d0eb637dc2b78f571f6237242c883a28eb700242c682051f6215b42b98df31fae37222d2c15f0319146e39887d90ec21ccc3ca87f5090e0dcc0048da50b4a372402f85910a360e8c248c4911bed16960af85731fd9146e243858d0e661e543fa83731baa002402f83a31f62146c2b685a51be618241048edb0d1a1a8c3038df90b6e18446f844879bda1d6c3d687d90fe6121c69f475b809a3f42243c0090eb63e346fa854b1bd2119401e84869fb3064c2c58207083d3f5e104819a9fa73bec7ec42a18412107a0cdc05b02ce0a840cd4fb99f72384a243c371001215c47c684870a8a3fac6f84fd180123f0e2b8839488c31fd441184609123059c4484095812a00a27dfc27305023f7c6e44f1180ba0e8a751c4e5074600641e384f91d453c16004805f1f7a37247df8df49bdf012c6f781671b9137be02580491b923694448c2991da91f9e3578df88eb715247c646798b1e3f4a2d8cd85005a15ee0828068892315bc7d8445f8b6e175a22ec6051e2100266f786bf00110fc602e83f0882f117426743b5882e133a102c37300ba12441d14009801237246f182051bde0ed402e8da504ea040c22f8df70346012c7ab875b104e1e1416486b91fad117e3538dee876b00246e48de31bde08142c18373076a0e941d184711fa215ec6fa845f1e0a37da2bdc6b31bdd117e0d1804b0af500266f78de30d721acc6f7820500be3c146fb83f11b4a09e46fa864b0b060ed41d28373074611fc27f847102ce3fc402486791be615d433f8009104637a43ca88210e76117a004cdf31bea37dc3258def06d215442d880090aae37c233ccdef040a017c7e18dd48b6337d42a883691bee192c6fc8def040a160c1b98c5d1be61ba42ba86d9149a224433c85b10a8608d432940098aea16cc33f8819104620a43ca87e70e76149400480e4840b0814023800d003a37b41da83a51bde0ea46f486bf0d4e1acc2ad8821071e378c6fb8df51b0a09b424b8107048a3ca451b8dc908ea016c6d24f29820e091437547f790521fda102cdef0d7e0812211c3c7099d08166f68def0d4e1ae43598204883f107c25f8422903b1544226865e840b37d46fb8de3076a37bc02683a91bd220846c2826d020e09146ea86eb040a3722375c1a304ee3ca47ab42059bf237dc1da8def18ba3f0c7758df3040a1b6437580651659200640e88009043156c4104f8f89fe3e3a386c70d1f9313ec28c482188ce3f223c6c83b0f1a0b9a1dac3b510423fe602c8d609fef0cfc3878362904337bc1da86bf10413f2e04180ce904337b46f180471042016c6e48fcb0212068c7e348219bc60dac0238da50d4e1acc6fb8df50af211d413c8fad0c9620827e2c0531f8a3f327efc1671da915ee2bd8f570c9619fc7ef87629e07059c7814fc59f8a1d8a7fac371071d3fce275811e876b0ed46f74fed84ea06327f5c3f307213f9e1b8803d1fcd20863d688210cfd3f8e0fa85ea84b7096c12a83069f8f3f1c03443b58d7e0ed46f181a31fd93f3e1e38420876b37547f183b51f9d3f8e0258feb1b910ed67f18ded076a3fc403487310fb21d843538df71eae3fb67f68dc89eaf057c7ab4fe3809a1a9c6fb8fed1b9209dc7e6875b104e1cb47f143b5876a3eba7e8c27704ea3f446fb4ff182060fc46d242978b66172a149c293052e0782098c1311eed117e6c280a301c90fc62c183731fe10ed62c1837318ba316c0158031005a37a46c2855b076a0e341c783f107ca0e8c22f8f749fe30ee47d24fef840e3baa148c291060d3fb66ea8feb9dd63fa61038d609fcf0fcc1c64fe587e20f942674fe39f9604240344f0586e616041dc8f048d071a0c2a14fe1876a16ba7efc79510453f7641487e70a4920863ec88208f47059c0cc47238e461e8a7edc827102d3f660828d849faf0d3c6fc4fd582be012c7abc57b1ead3f4e14d81989f930dc47e44fd189223692340c1c1060d19f634085230cf93f3e35f8de29f9301047e44fcd82be15f40c64fcb805600c40168d851bd2119c1b8855b1f930efc1c74fc78e663f163ca87af1ea53f0e1048eea9ef308240cb4e139c26) (ReplayFast.packedGroup 6 0x220e2af812a88db11b474d483b8a1204d21e4c3c900e920be62b8c59099d20a61a08ec0904f141c09748258a96167a411c5890745200e401871c903f02943f044bd897a131420e48178e2e0d92406c4fd1d1d2016273811e90071ebc147818a8feb375c0d28dc48fe308243f4c58b1e151f9e27c8f968fc7141c1a58e8e8fc303cc07b83430fb3141c74745eb900217aa3ebc59107451f562c183a285433acc150418d80b606323e9c3ab1f551f160878e9e81cb15cc07247bf862a3e523ddc3151d59064e1b881928f73012c794417186d63eb20aec15d02e11ed60ab8a928f5b13b475f417382ba05ca08cc10b023104a60868128872f0dac1cb418b82be062a3cec3471d6d1e0e3ce87828e8f1e743a347ab8fc61f823cac7e30f891e4e3f187ba8e671e54399400b8fb2002a3c8c7d90f591e3e40687b88eef20943bb4785905e1e12390c82f0e411e2e41787b48f1320ec3c445258fd21492258c7d709611e263e984b08f0b1f5425842e78f220b9a3b1c79305cd1c863c782e680171c84005475b8a6e17623a2c10f1fe51cee02e8fa68e73014c7e6473782ca3e2a398c3771e951c7e3618f9a8e3b014c7a946ef83563caa1f0c37107c11bb619d8ec48dd71b0c78f46e986e23bca34bc3711e1d19f602d8f068cf3017477746538b0a3c322f0c10f0e8902be08980ae8b771b1432941c382d2070a2d8c6c30dd1168e36186ec8a431b0c377419582ce065208ec10f0239047e087811e824b043c092418382ca060a0c0c165030105f60b2817c82ff05940bf438b86e20e2a1c8c3710721147e36385ba87470dcc1d1423782d608da224c377089105ee0b2817a825f04440974135822204d2096c1110259147618b8e9c871b0dc41c6438986e20e2222ec50508b908162c682048a37015c7f74491868a1a5a047c6c3011d121e02f8eda83e70dc4778419387d60e320c6c167032603c404f40e38ae6057c071818c83db07b417681f2890b17e4321446b8c16166a230c4b3096e10721c7c55f1fcd0a661a08ea6851f1e543b1419988e203da0cbc3c907f904ae1e383fc81cf15c438e40e5834a3d5c071cf470b4100267da859e800713142494001801200040d78de3000601346f78dec8007002400081a71b92000c0718dd48007002400081a71b92059c0d78de31baa039407f812b001200046f6857106d60eac0018471072e1eac4018737034e37246ea8d6108e2059c10381970326162c13980e7024e3e3a095c0090002069c0958dc881cb369414c805b01c9000e0018dd5001200040d38dc900b6059c0d78de3053203967f481928007002400081a71b9204ac6d280ff0005035628380a1878e106a035c1670332065c14782028007002400081af1bc603546c28ded06d60eac0d38dc900d637dc7d687ab10061cdc23a81670b2a316c4418a610786119c0208003032e064c2938273072203940508029019e0b2627685e08007002400081a71b92000c6ea40d5801200040d38dc901aa04ae02b8d6081ab03f405180091bda0eac1b58001034e37240b381af1bc637540358df71f5a11d43d588030e6e03941398fd9033101ae0b386788003002400083a5075a0eac6f48ded06e201ac023804b009237246d285911f4901ae0048001075a37a41b883ab1bda0e946ea8c5d18b601ac233804107c20e3c2a2852b0a5e149c2af85631be237d406a84710912122c6fb8da50ade3efc325867f103e200c3af87f11f4216746e4860b00be3de46f940d59d46128a035c0d5001200041d68de906e20eac6f683a500d6122c02e8891074637242b585891be604ac3b187950fea1adc6fa85490b3a183c35e8df882570dc402e83a302be149c2b58c5d031a09cc07b80f51ac20044283812b08260e341c784e91d6901ae6c2802d001200041d58ded1baa369405180fd00d611c42448df71f7e039439b88030ebe3e846e480e382ce017c2c88fe9032d01ae0048001075637b47fc800900020eac6f680d5074a0eb46f486ab1bee3efc2b783710746149c2c885891b9237cc0af8fb30eba1d8c3af88290f2a200c38f87f5100a1cdc07181270592167428e85210bd6002c0fa806b013e3582164c009075a37a41d2860b1be23f9c69f40d5801200041d68de906e20eac6f683a50592119c020838f0a4e03546d2848b1e2103560048001075a37a41b882c908ce0e94020838f0ac637d41f083ab1bda378c62e8c5b020611842388485091211fc6fb856f04f2192c33f88171046209c3ca87850e760f1c16380e5099e08e405084ed01a911860048001075a37a41b882c908ce0e94020838f0a4e15141d58ded1c260e8a164c001074a00241d68de9075637b46f183711b0a041c164848b00ba0e8c7d385270b1a16446fb8dc90dd63ca411c8df508ca19aa164cde31b0a041c0008009075637b46d280a308c211c42448df70ade09e407287370e761ce440187950fb21fc4411878b0cfa19fc164851f0c9616746fa86fd0fcd118600083a500120eac6f68de31b0a041c1d68de91b4a3c141b883a30b1a16446fb82a904f227ca1a7c82f0f7d0a8632684cf015a11220cdc46b1f11000e10382a080030024243800108e212242458df71b4a3efc0cd87950e661cec07f8002833715bc2304001890e00046f78001090e00241a78da50336146c6fb856f0b6201740048efb04e6))) (q (ReplayFast.packedGroup 6 0x3fe65478b03063a1c441b04ff79f1e2bdc304825504460cec5708add0dea3fa4575831906c227840ab8ff69fd3171418a816f1ea62a3c18e83611fd23fe27fdc769039d3fe636984d51fef1c5c5814f538b8a0c547f48eaa9d1b1dac394811895cb09545708ae50b8a0c542f38f5314c212947464ff3867608741b14ff1836607327f7c5c909ba1b527f6c4dd1e410a4e27382929fd70f1c1fb4fe99f22073a7f3c22b0cba3eda12acf8f04a914963e084528017002c29245cf8ba6173c2a142938e263e7a12ac29304aa2a3c0a589e084ab0a4c57b89e104aa139c0ab8b029f4b1c547d24ba1862219743684255852627840ab8b030e2e3e7c12a8b070e2e35e47a98ae50636278458285e71ef2127424c8af115fe2e8458084f3087619dc372880b8f9a11ea3c5c80b0c2612ac3c588089fc31c2c5834fd98bce3c8a7ebc21f1fed3f4e2f386e29fa308b41354fcd90561d240944fbf8abe3fd2149c14505263eee09f8a4e9f733a0c1e94fb786223d2c3684fb38efa1d327d8c58b03293e5627381209e3f067c70147c78e8e1f1a787c1ef1e1e07a212ac31b1e3e043c73d84e704aa0482787c561030135e618d82191e1d093e4188777049d0a160c2828494c3179c40545378a5614da149c31b027e3e545328a610432287c09c8147138e298c0878e851cf6139c09081e304aa299c2f3871714ca29742e186f51cf239fc2088d7884ab0c6c361833f09f61c440f085a306c219440538255052608da530c13f14c23ebe0a38a6294c304fc7ca8a609f5b04e44e34a618636299438b8f1f14ce0d8c1b2833b0672287c52085e7055e0cdc1698499146227dc530822b030a038433b82891f5708043bfc7730efd3e5609f8139028e271c531883589ce3e523d5c8350f5614327d3c7171f4b0b4c1b24fa18d560d827cdc5c31017202c371478b8f160f627cac7191f3d3e3e0a2815513c13e2e7c881c89f131dcc0fd4f7986720b441b04f53866a0cdc5724f4b9d9209327a3c26f1e570bec0f54f2985ea07aa78fc33f0e220d8a788c0cb02413c3e19d83629e1b139c6b04ecd8cee1b82762c30d09ae3a4605e8118908704643c787428f9b1f344214e838f2620d229bc5370bad3a0601f817a9cfb15740be4e7b89ce3b4273bc4e702450b1e12c8243058d39b602a8e909cbb029c11b420f80ae083a6bbc32d0ec707fc3b98762801300246bb84111ced392e27d85a29b4b11346d247e980ae1fa2718c5730b41386e3c68765039937f631085ae9bd300ec0bf4dc18aca05f26d0c355060d36162ad8fe080d7159c0354d578a063a3a132c03f0aca09940c04d1b8f9611da68cc03d07151e1e1d98d848e6b159c02183908b7316e40e14261806201a20f2c4cf017f02a422440a384be0602035c0431fe900266ab81e51cf601ac00483a507560eb473b8e6d1cba00f41f5826103e60e2c2a285270ac637f422584670cf23a040178da11b82091c07e80a3017e05ca004c0091cda3b146bb457b83ae0c1a130c3b1032500260268e7d03ca39ec2b6806b04c200ac01e803b007239746fe8da10a960024035804d0e6a0aac2bd473583ca39ec73e860f1d0638c4304854b00d61d64783815d1c9607146f442619aee39f402681e51cf615b413083948e67119c1f042619cee01b40268e7d03ca39ec2b6806b0f5e1e4439987f30e6a01a408480ff020a05540ab8e311c9637046d08055014a098474085490b3e183c741851706b625ac4b780288e6b00bc0188dfd1cba15de2b383bb032507960f28e30877b156c1de819288db01042364193807a064a209c78f09610ed620983b4852b09740c042598486154c0b941e583ca355a101c22d054d0796101802b005e07946fe42039cee0a5439a806b0406386c2bb872d00d20964736840d1aed15de73e85771cee1cd479b8d77081a39b412c8394858f1e1c16347358096080c70d40bf8e6a02fa14ac1090529096612c83a9007a3972294c275166101ae03585291cf6355c01d8dfd033e386c1018e308a5306b46fe803b1aad01ae0358d56852b1afc7254259874a0ea4766406b80d637f40cf8e1b1c6206b473d82038a3635da035c2591c9601ac70d81a7040509660d782039c6239ec0f2c1dd1de101ae68d8d191c6207940ee817f1f32149c294825300d6080c00b819503860a5418341e584b20792004c009072911a61e7839508d20df2783c035048205ca027c04f04ea1692782c56503013bbe01b83a71dde05ca779c22d06820a9a778c55d02fd3bbe3aa87ed1f193b6e21e8f749dab090437782cb8f0e0b2a0f2c1e502f53b3673b8e5d0ab6064a762c40d1ced3b062b381809d7f18ec2d74eb78ace05fa756c1dd02fd1d5e28384a88e6b1cd43ab44018ae6069c0c543fb87f612dc2004ea78baa190a751c4b30835083e107858b1dc51fa610787e89d3f00a4074809e88c70d0c153441788c6105a74ec7690ec5384e0528efc9bf308b41334df78fda166a22fc55708bd37d6766859a9be70cf41b14df18266289a6f7c345060d37b60f1861d044537a61ad82289bc7157c2eb4dd58ae20e542a58fb69b9313941fb4da58aa20dfa5d0cda51602036c5d04da581be03745784d8588ce3fd225fc4bf0a31358618e81209a7f0cf40964c5d868604b262dc22f015d1fd63fa8dce98af13b408f4a9389fa04ba448c7eb0b35) (q (ReplayFast.packedGroup 6 0x79e2058c9a82bb2f8464b804d0316043c08a81e7031605746318c9a82bb15c40be810f007631340ae803d192632cc2b8846882bb022c0e2815d1e720e520f3c02b006200bc6498c4d07e6079c0464b8f8a960df240ecc9f075a324a38ec3b107d207ca0bec18b02fa1c7464f81ad103a313238ec71d103b2f84409c03b19a91c7662681a92035130e021871c82fb05f40c542fd9026197a0bec2ef05fa2e3c40e8c490ac21c740ef803f02fa09ac3598c01206a13345c78c490e3a0034261903e98932e3c40e8bdd206a13342618c51189232f2628cb8f103a2f7481a84cd098631f4624ccf90772107240ecb8f18921afc40e4c49899a12ec08a81110e3a077c01d800d00860fe42ee861d2066087404f902e903b13342618c5f206a40fc26184cd1e5e317a391c7231039300668a8ed897bb2f740d481a318912f76639819f18a12e3e5c78c01001a015c6318bdc98032e3c6008ee4997b32f40d68c5098fb06bc6824b8f9dca0eec1e08635171e317e7f08c7d033e317a7f0c1a7035a312276cccbd034e31ca5c7c1df0e3a00ec26685dd1db22e3a600c3b7099a130c60087f108493b960888ebf80ca093a68ac1af034631f2682c1a918bd33e63178585205533a6103842499ab15840f3817e9947043c0888c819902235c0a8889c990304e40a288aa98c70fb47ad4c23821e04445f6c8b50272238a5c7c111021e3d9a593c0cf04dd1ed6089811520511cb608981150a7214ec014471d83be3f820c5cc2319d2013438e8cd5164e318c01b818b074a33e40878111078234140d6872d00d21ed4250818a8e5b062c67c83c11a0a308c6748571009a1c7466a8b8f0e592c9e593803b17d930061039010814715940514b8f9e6e4112593c18b19f2043c08a8bed084e021a38eccf90776062e67c818b0e3a335480b8c0100b233a41d58d05077a2fb23d7c6bf04d51c76088824f075233a40c58059180113262ae8ebe851f0eb4127418b99f2062c5c78ce88317062c68281110756093a0c5ccf917da0ef466a8111099232040258b27184633a41d4857d0e3a1ebc147818b03ea3ddc6004c2399f22e3e2068c00964f067c6518c630076077480744c999f22fb41de8cd506020bbc17b84bb05fa13242c28f0b20860dcc77290410c7600ec01c85af18c6308c2ac8d1504de11bc123844d171e0194593504399f22fb41de8cd50222410c674504587520e52821c3a9049d4106089811502ce017c014503f8fe2108281ec4cd09860454088809f0416106a81dc1eb2073133408784bb022a022c042803d07ed40d610380570fe240d281bc547034e167a81ac4cd09863c2420d5033821e0444546503189c20c5c3694f0980be3c22817c4cd09861082816c78d0fb540ae2ab85aea05314b42978028a04f0dcc20d4f4181723d02473c889117204dc47346918d220a9a812c107048228c2811c2cf04d54086238901f809a0e5a1c6cc931936157c1c6501d8226044424580f29967152c2a68c9300863132657c56f0b4132ae2af83bb071b0fa41c64ca78c5a16ba5cbcca7182a324c17784c305ee12ec17e84c90d661ae435386bf195611bc6598521195e323c135844d0db209145cb501b8d7e323a80cc60b0b39405e088824ea02b1224153501386e61092808c1150222027a807c113022a05fc0b2852d005117362e685d10a8501ce275807300da133c1788122a01b03ac0778028a0170dc41ba83f69f9f0d0c28180f109513eee1a180ed0259073e03f81248397073c16c81ca800713fc00184249f1f10ac7e74e5382a6229a12ace5307523982127cf8f04aa3eec1274f4189b2197436a8f411d61120624084cea0131a341a290078a0a168a128cec904a1401627f83a10849400e34585010b453c86383868b0e3d134e26987ab1e410d262fb8348a00303640944349869214827ffc83f0dc106562c781948f7f06cc3df4ffb8cba0932744c4f7066e19dc7444ff980ae3bda7fbc2050fae0a92292c52510613fa619b84f70dc5092e3bb824a9fc315840bf4ec586263b1432e8747106e3fba053c0a701a53f2626e86d29f5f02a47d6c64f08913d963288e5c9d1303843728e8902512c1e3888fc884ab093c12a8717027e3eba578c78d0eca072212ac24f027e0952572c2d306c1290628286ea84ab2bc4572824f04aa29047d74779861a1de2520c31d09ce048405889f7141629942e28f7914820c543bc8a3105a60d941b0833b04451de611582b302de1de2581cde11c662bfe2b0817c95e3093c09f8fac95cb093c0a38715049e04fc09c8a6315c2271a547c18503f1278638a8f78849f27841278b051f1e2bdc0ab8b030e32052c5478ae189ce3e7a56ec4e31f3d1c3621b84e50e19093e12a8ae11f1e2bdc1278ae5055e171418a82d115e22b744f0822b02de2bfc3bcc2491ff61de257fc0b1016a02e45478aff063a3d92575c70b1db92b961698aea849f3e3c57b824f06ca1bcc7f0835d06760cfc5728b069fc33e3c57b824f06ca1bcc12a8ae105d20c645758fe915b9093e12a8ae10b8a0c547c78af715ba3fdc583833f1ff23f8437986ff06c22c0c18e831909f62a3c57585a3093a05bc3468aff15e2197405e822b049e1b527f0cf8f15ee3fdc583833f15ba09545708fe106c20c647f48aea9fc33e3c57b8ff71fc13fe619f84d509c23fe27fec31d06c1) (ReplayFast.packedGroup 6 0xec08e50b585762cfa71ac5e7216a3df471a50b780ba03da85ac5c50bce38cc7658e349d6f08b475b41c984d20c1c0b681b1039142ce26e85c30da942c62e481caa14306cc649427d89be1e2a0c4d0a10da5061e19a876d04f9002e0c48187001542be062826a9e3f0cfc78f50ad8366071a855c70b20e142a601e8f86a14f088c1ae50a5867a3a3a851c4e907ed428625286e29f27199c3318d0499270c547c98c92a13f141c7c75043865a0cd45d54f778356380a78fc70f20851e2e19a85e70f153c567bb800d1eb91a2617a81691e2a1a226e2cfdf08491fe63fc8f1f1bad1fe60d381ad1b891fbe3fc87eea13b381c0cf8de0a1370e4439a803d03d141b618f817520d9426619e83608b17162c303509780ee01d284ac05b104d424e7c2882687370e6c20f468588861a143319010a123173c28fc51f0a85423e04786a51dc9423611682a2a117141c844c4a900aa3a3a843c31f018e01f408e4131822204c409650859f0a04b26b6c4b3096e10926b4cd6d1ad1420e64881af194142060d58cbc9adb06bc6b64c719922068c638507f873213fc20d4759999606bc68846898a0a1a243ac8520a0fb179c2e18f230c260b64749507b84ae0c1a83cc31f02ea031c1335077845a1a341524fab9f560a12767cfb1032a3b3a83ac01101ed41ce0c88212a0e31a34600506f89e632ba770c1b91dc117ce2e985f29dc30d1c770506d80fa07a276cc0d9095119d62758ed88ce319c433a88918fca2242001c05b000541ae04184ed025541667978a82853308b482582990d8a4162834c0df0cee0a22833c7011fdd419683080f6a0c7418c16182b9166d418e52482b713f9418611780a504cd417e2fa86f09dc317e47705049a0921daa82ec2f3045e416e7c28e8ea0b308b414c83410d8e36120e0c1c10a3d415e17a81f0a08717d482150558c7a383a829c37b07ad414628385f9013a3e3a827c16b1fa517de2fb808ea09b1b1c0de8306a0970c7c0bb866704d141261bd879307ad411e27f8f8e84fb09f40fd50078de61a348035045844219127c2c0991f09410e2828520812b026c04a4ea5822608bc752428d83f20b8c146501b812e406a0e7c0c7039d41066b48ff91c0140fe7bb800d1ee540e63258722a06f03040638028870313a41c05035a01a12a27e5c0391f9540be2c5902980b63c2a813c06116b5408e53d80e113d1407617d82ed04d1406e0488028a0270dd4809501789523ad407b4ba594922e9406e8af2a02308c42dd47238e4600d2807c107035e1f4a495c26904d600fc0bf4927924e24ac2a14fef935226ac2a14b6d8b8a2db278ac2310cc63c527f0c4dd09c22b2228fc3cb0a3d3f4e11780289f9303dc02e83c28d2b1e1c5dc463f8b5a18fa349c6950d253d560608028899b084c7aa8214897712ec266903907f93d060908f4102453bc601d8ef09f5300ec7c34f5580ae1e8a7a0c03901113ce6091812100723dca797c70717ed3cae11883069a2b34541374f1186ea409a777c31f1ddd3c1e00f80f687030e041fb4eef83d6094c1834ee58a120d2c3784ed981960492301c6030a851a4e349854298e713ac6394ecd8b92073275bc343060d3ab601d8eac8f0f0c843c346178b86185c6d24dd5898a0fda6d2c5c31f9136162a1868f03220a9268ac2fb03e1195e32b8fdc8d1f1a1c34785429a0b17b42f8854288c708b42314cf98642048266ac42f0c8d17ce18f821b02ee06e40f545ef8bde17cc2a14a61866a2982666c573206d01ce0878072997b15547774cb3874e3752164c00f0591318e3348c62995f0cd47e94883878e220a235c56d08d5154e2a48cae88d3154c2344c9f809a411264dc3111e81317e27b8c5e98bb0cc462e4c4989f23122344c5050d112076272881c974313645d04c978b06361201ac0351b49324e18a8fee8f0f13ac788417180821e1a028c05102e1323e19e880c8f5b043c3d6479d82221e7209ac507026931f60218eb68faf017c3eb473780861cda639c121024601b476f40c981920492631c22d0196408a62fc3370dc131762798ecc98a313ec1a285a298930f1c2148420826b0d1c04e81349107220c1fc46df8d1a0a9a256c0f118b909f674386e30dbe12b413e878c9867093c1a58b96982b13f438c8518980314241a585a297ef17d40474b979d1e093a41dc31f1e5609a2344c6010d1216c240ec3c708520ff21f7c3ef0841066e020819b1f7d200e1a5824e8eb317ec2a14683885604aa1f7cf7700b2106a1f3c6890d050f8e1a5883a85bb0f1c26783e708410a2e1f183ef099d0a2614582dd051117a62d985e88e5b00bc2a687d28803012c200446b8a8e11aa1cac4e9078e3b6a08ac113022a0e522abc3ab075a3332234c24702e50fce02e901c81c709d407143ed87d2175a1c6c3a50b5d079e02983f282bb00747aa402b993605741e0818b0056079c64b9017074a0ea41c641e783ce01645fb41e7805605740c58be10e5a155c64d862d07da175a015c15d17c200f401c8c9300560ea464b81e7172d00ae5f08039182a00ec626803d192600ac0ae817d08d2325c35f8c8f071e01241f88c3288d32f8401c8c150076313401e8c93005605740be804d20360e3e1c781071f521d621f9c57d10050e3e2aa8f0682bb062c5f0815d074a0e3c40e439582ca00ec014415d993e057464d840d17ed)))) (q (q (ReplayFast.packedGroup 6 0x294106832105c60c1c08e868903ae199c137420da0c60b548908d8b020a0d9a105c20d041525be85f89ab12de44744d5870112dd0a7e1a59071053b400c07b4237853e08da106c0a702f60c7484c82d303c3300418e909906961424254829d21121f8c047810f0d8608dc183820d03c204748018efa82f705ec06b420b8416029a4c5c8b502a225aa0bdc17b014e0cfc18d83611af20abc16882d3225a40d48938f67225e08ac19681851802023c33685e31f5524de00f8019013d1e6e0ae8023013d1dc60d78d62844f357c0d68d6e8417082c113476382d6009400d80f3055908de05582368ca3402405342378ca208da354c22b061e042c0d98d7682f7035c7b380a7067e300404785090fc64224254912f0fd21d8c86d820b06320d9414e90030d5203dc008817b0ff11d8e89480a7067e142425480d9224e088c3b18363063244b23b1c315011e178c600866d036641c481a822b065a1d8c0ff810b0ee2273c3be9104814f029c541806116b91e6618784db1d210c963cd8c5c814f0c9405380d70f323a1449b8f631e2e04cc4c58b7b02aa289a4c5d0f120f924de5db815514d91e660538f630266029c78b8b71044a05545098e35144d0c960538bbf02aa2a02064c30b05622e843cc8f3a814f029c6bc902701923d9c74286f515ce0804173c4dd21e50806584813f14d903268138201014e35e416883251d0a2e0c19e82af0636032417382d316e50b9e37a907d05a62e4a064ce850dea0c445d1822b1316289c49b893521fa0b9c5bf8b810192030c281905a931708ac74286f520fa29b44c5898f21fa2f3c28380c90186416a192cb830dea0cf41579035224e44bc2f38185064a08ac169912c864b0c9428184a901b20a0c3bf81fc864b0c940a58f69159d0c9653d8ff70a0e3b62100c0a7204e0c6c1b08339067a0c946bc82009c9b3a540fe4ba38dea2dd47ec8ba284031bd457391311ece448c2f381851d0a080415d89e914da13dc7cd42018dea08047d88e0e96073e440e540a7a04e2c0c7b3831d1ee20c5437a9125055e0b44891912b15ce0cec0538e4d05a628e2726c13f05a62bb2053cf710b8a1bd41989131062a3d9c0878239045605bc7268edb13d2043457881b1060e432c53d913309da1eb41ca80a7024144ce2ee8dff1f323562865c0e11fed3b6e115810f027e0b9c87e8b0d161613ac76d8395219544c64fe813f15bd449637a83151ece0c741b083390676448c8958ae795ce04fc513512395e604fc5244b03a04e449419e8b03225a0c648918362960744bc89486f50472448c581512f93fa052c550512d9472052c558512b8bce17140d981870eca3fc2894ca1302962a9a893caab0296289a81acab7029629227d9c22b056613dc19a867701c20a147d981288477140c81a41c7821608ec0e38118a24b37cc891c1330445448616a90631c490326275832300fa032288fc33d0ead434619890d0a1f702d487d50dd9b822bfc7cc87371d024372581c16f0b8a2c0a87ac33921e944761858f22a2370c2c3694f4b9e96444a88cc443099d445e22280af05fe133a79ec58d1e79445605c8eb09be70c746f9511386221b525e8c00f003e034a5b8cb69177e3c5c5e08b7b044a38d25b6cb710b862db25b8cbd116e14446283810f1d7a13b43d683c71d6a431a887c411025544362088520a21710443f151098042006c04f51078d1a1bc2803c345200d441615a8286a2071c2c7bc4ffb89d2133c1f2846e84933fec12451018a0a150c34986010de116ee11a82a4888f111c2dd4f698662434433b80df1ed143fe35186af0b7543f632e84d901723eda868c4f321a1190632484110c8143ee05c8acca1f30c446d250f7882204b287ac2d106bd43ce2e1878a85cf037c7fb424b84960b9a105c08f04161f8a74ec5830a850906283823d85d23a3a0e3c241047a3a740e3423b861a08ea878c329066a2f027fdc77705cd2e0e8218b7506622e0a3a1c3450d1a16e638585a285c70444361834b0a121f8c04790030952422407b80ab060e083610685b884771cf43a1878d0ed20b8c11d81c69fef0cc433b8f6918b91c3e3878bf69c9b347457f8c6e84031bd42f38e4c83fb080416f81fc9ac706a46b1466581da3fda330c0bd1ff517f633286610bf93b060218ec0a1df087419d835e970f43bc5c382bd173943be15982b717153c1601d8f048c070e7c2c945fd8bfa180a83ad0e320ea0222876c54d02e543ae18481cca1d3003406750e79e4e4352872c26b007e09a2871c017001a0222870c023002a021286dc7e3068e436c1b150df98ba29ea86ec4e907fe131423750db8416023a85ac3d71d063fb2831d063173a42d452b4dc59b8a085a86cc5f91f1d2f462e48bd0837f06fc03c83c8a04f409c54040db81be036c58650d792d61be44d64de982d2059c1094675864219d40658de8a1ab099c85e817ea1a715842ec50d18cee1b926c2c22d0cce198c6c246818d8e1a02867c0ed01d200a2795c6c51e553bd62748ef4a19b12dc865c3cd1e8116e603885b8839f13b419081cea193111426750c78a0e3acc82d4f558f0e0c8408784ed0f5a0b247aa8cf8a18b05940b58268a18701747cb50c189e619dc62e843b01be202a85fc10f1d6613b44c74de9a17a37a413350bd84ce159413550bb86860a9282ec50720b942e619080c704da) (q (ReplayFast.packedGroup 6 0x33c0148f5900ee07ba118c31f172620ec13581771241031611e831f0a0e056428590131f1e1abc35c86bd0d46431406286330c7a108420f84c5202208c41cd84970d5a24aa1cdcb710946199c33a4231883e0e6c1d986670cc9031611e831f0d5e1af4862850702b2404c2858ee10462031431885d3083e19d425684a2818b0564283823d04623b8418f86af0d7a431435186b91f1e404c41d8177179e125c2568425098a24ac80880c50cca42542c944ad91fa1ab4256826b05e608bc4b74bcf82b2141c7c7823d04621abc35e883b03e605dc35c87150a162f3c6b48dcb18c60eac1d68d709b97056c59d4c639c4e0ea47144bcf863e431428390130cea128a118c31f0d5e1af486286b9202610bc1cd84210c86173c262823121fd2e967da8c9e8ceb1a141cf86648ccf199c33a4b7196e20e2a33ac1770ad119962a181bd2121180e0ad815713e912b611683430cca423211ec50702b208f425686750c4a189c33486bd174a3e5c23084bd0c06032c6e54ba5892e141c411805d025d19d6256823d0a0e05647c787150cd2125c35c86bd0cea109420f892b0c7a032c062882700b63a9a33ac6bd0d7208f424b86690e2a05642838f8f095a1f5c356892b084218f475383210cea318c70182f312df42dc096492b898a12dc30146ad818a01744134603979e11ba28fc527074512b624f823c818b03143f08826847b141c0ac823d0c62186c2108f8f07961af435785df0ac23b1a11ec1590a0e08f485284858266088211ece91047a10bc21586370c4a056428586a3094604cc2568485090e000c77b44858642141c3018827219a19e4212423d8e2a1af40ac86ad047a190c24285f112de3a9a11ec507047a147a356cba50d7a141c0ac850b06421abc747882721720bcc75b892b02ca128c296900d09160f3420e451f8b561ab430f892b202608c428f4ba58e2a1af40ac85ad0c8612142f8896f15ce382c5d24ec79d1e3ade17982e904d1382e2d686bd0a0e056419086af09363a3c41390b905e60d0c86a8269018231f47e4496f9f623eec78549218462341247ec487095a1f5a2afc01f002202220acc71502b1094e05480ce82b3157c313861f04a61fa45738ba50abe189c129861f12421fa4573861b063e2e4c0ac8f9312de024c04c88fc9bdf0f0c357873510752e4e0b28e0a84a724842af86270bda17c430d86a50d623d7c4b1831f04a60bd40f5816502ee097467c84b52022150c3cdc15b0f35094e843810f063e094c0f581ed17260c0c0b480c10236431a490c71512c61c5435e855f0c4e1054312861f0c36024c04c89211bde1fa4753cae7174937be0e78d6306e237ba490c7150d7a248274ac3730982132c20d47a586321e92066c31f1d2a09a4136816b019a417274ac31f0132024c0b281751f0a413c857455f8abe1e1c748c7151ebd380e008822f018a43526f6c1111d6d157e38a89630abe18f470148fda10e35ba42cc06b03ba0fea2afc71512c61c547af8ded0d7a380c31b855f0132024c04e87150a16421c25186af1f9e35bc7fc815995ce21640ac88fc9c07026404985070d7a1c546f68f111ebe421c6f7457ba106380a129c31f04a6097467c811d097215ea71ad0370241382e0b481ea9c073264650862b192937b638a89631bda10ac38a85070126026478886bd1ebe073c6f7c6af1add37b638a86bd12c62486379809d012602643578f5f217235bc0ad89208c570134659451f8b4e16ac356862b125605ac17d851e9bcb16f40154dcb8116350a6e3c1f307120f842b1826c9b5315642ae82689b17055c0a989ba9abf156c7fa455f885e357c7b687150b5a1af435783c31b160c7c2af863304362dc46d483c707fa106c0ee850704da24dc7e54da986e21cd41c882690a5e08bc7c2896296e3010c5b8455f863e190c753855f21361cd480e4d8b9abe10bc2d683c30d5e1af438a8c7d04da01046d48d8b044136a6321855f07220f1c20d850712c5362e04e89629aef055c0a389d49abf1c547af805906e6357c38a86bd0d5e35bc04989629adf0c84827826b04d2059481b4d6389da0fda6afc6bd1a2b1abc85c4bcf83e609b2007c00f001a027a5d2c15b02a62a6a5d1c5051dca0d2c10284a897270c7c7a34b878abe0e225c1c6c3045a37ba5c0cb81170e06b45c14b87835e2e025c1c1a71b8d2e065c081a9033e382a5c0cde50346372a5b8c31f007a010468a4ae795ce38040d78e0295cf069c0d18e20959f0c8408789ab9d7a3f4c183498f8baa10ac835496f82b6051c56d4285865a0a124b1c50b1ec511de27784769263005c7834921926224843df89628f37055c437476789ea038409446eb9fe21d9c657468985d2168a328c6f5195d07ee0d981fa871f31f457f8f9907f509c65508adf026e27f2105c2d106c907860f08df283ab32bc7638da482f73b1c36940a784163d8c0bd80a7063a0cfc57281d484033e64740811c83ab029c19f817b063a0d8c053833f1dba1944361817b063a14142d186eb04463a140ea80a71d9e082c801827101b644c48918ae7161e08040c285c31b5107560878ded03aa04747b2830681b7036c5d2436780620e3a171d1090f36150a0c1c737030615841fb40db81b6408a106cb87166e2cac1588b3e8417029c1a590710d8605ec284808f0bc6082c6f9896f09524224087829f0156) (ReplayFast.packedGroup 6 0x15742bf80cb049e32a431d8133044607745f840cb874a08ec0f9815901961ebc35c8ef10aba1b1c1d487f719b618b42eb87fa8c5b18b43fdc6c919ad1fde35980ca8f5f0ea46684159874a0564065855d19ca1ae467a87af0b0a1acc6538cef0d9233aa3d7c3a5047607cc0ac80cb0aba1a9c7708ce50afe33b435c8cf50db21b0c76c8c99184e18ec35f8ceb197218340d18b5e8477032c3d78ec1074a01ac410823a8f5f032c0ac85971932032c2cb83a9192915fe2bf8dfc8b2f15dc26584b9184e2a541ff4577899612e41fc881307ed08ee17882ff0cd21eba065c0cb02b23a7c066ccf70aee2faa065c1591e0e0e940f9806b093a056417e84cb05e20be425c859701963a147b380cd06c20d8c0ef81dd07fe0b4c76040cd89820be474783a504761fdc1b88ec100d60b4c33480cc8fef132c17882f909720ffc35e871d984e0d7211dc2f105f2077480a40cb8b2e056417e84cb09820be425c8c7d019608ec1ff8fa90bd73a3c7b3423b8d8e0bc417c8c2721a618c41b140cb82b231f42cb82fd074a0bc426082f90972131c0b2812102461eb403c820104ba032c0bf80c106ba0d84251852d005218f4351823b0926016c76c85eb034e35da2f5cb0f0b3244c22cbc2f109820be425c816501ae048474281230f5a01e4100817f018214b401490891ec50bf61d58ce483270a5c0f94159a0263a741d2815919a607cc17e8193052d0bf674e8ca0852f132c25c84c316e20ff20c9c1591d3a404c6698567074a064c5f54159a0260e9480c83b10b32165c0d781a70146334464a8cb718ee309c35586b71e123f7c3eb8cd719be336c0fa820904e611c43258cd90cfe16cc2f5881a81470dcc1c986c709960c1426084b902ca010c63e85671d823a9c0f9806b038a056479e82390b120f3c2258f5118ea322c64380a3052e32243fd864b05f90ec674e83730d8e132c18282f1098212e417f816517f6159c7608ea700d6056479e82390ad6162422583b119fa34847dd8ec708ca09ac68f864b0cbe20443f6859d07db184435e8d2287633a9c2b581650ace05641c9871d0b3a3c14304860f07da130c1d88d1d0d7a330238ec1f3079e31f40e287ed0fee1c742e5c5b30c16172a38ec71d1fc333ec2618c9c8e3b1c747f04bfb99a210345fd5019a0260e4c1d285472032409e668902399ae309c64a50199d8201ac3348fc8a0270eb480950158d7a0d72809d0131d3b05942ae8e9ca02733dc808c40d17fd3c5e36286c30b1a3c5a7fbcfdf202a1f5a7f8c049020609827f0c40d1805380e6858cd31a1a30843258e0282b31b1c362837302b108f6035846704790fb63638ca507da32727e9c3a700693f2e1d68cd09f6b010c18182f11f693f262a385491a2e33fc38e8cee9f773a9c2c9871d1a253ed62bb8cab03dd3eae0838c209d3b1b1c36283731d393e4e01d81dd1ee53dc61d58f3b809a039a613c6351e752f7e08382608f7300b45ef45878d9233d21d8cea70c123cec1d88c7919d6012c2a3860b19da161c67980e5074a01ac2338465183a1ee467743b19d4e159c1b886c709960c1426084b902ca3cf42c483b11a42182c00443b19d4e16241d88d13190e151c02580e5074a01ac7638465184e1ee468f43b186f2182c7a88cfb076201ac7638465184a1ee468b4f698756012c0734f65847a01aa7a8cc7b18ee31e438e8c829e8f012c0724f3b8d8e3cea761c5891d4e3b0a79dc1df21a509861d6826081c7012c1b986c70d8a1b0c0b28ea70a86151479d8f471e2e038c6214f478d8a1b0c7a34f3b8d8a1b0c79d8f479e2e343279dc6c50d860eb466f8f1789121a62783c3ab075a333a782c54720313bc61d48ce29dc333cc1d48cde9db709dc1408c369db331e41d48c769d9f09d46214ec78ace05c2761c40b19a13a9e36386c502ca0dc42b385429d3f339c1d48cd29d23152c2a48cda9c531c5416990ee9c4f152c1d38f8c9c170c7408e4e03848a1c8a6f7c34709523b0c7474dcb89ca3e7a6e3c31b043e0d8a6b8c4a9049d16e619f85b89ad313f419e84a8902b0f1c40a4c63807607740bf852720512f3e12f8f04972706747034b7183ba31f254ac1dd1de129962be8f5092df0adc15c89fe925708143eb82a2924301840328a6491fb054c54a489d973619745ea483ba132093a3b8c01921d108ee19e823a8ecf0ce4168835c8e5b139c09245259742197429246ad866e04a2113c771044d19d616790768ccf06b439642c9821e0b22332c32f0ecd17fe18e909888d313547f04033806611a20e0c5ff0381187e02a8e9e898b0c8481b904f04dd12f625e889d029e215225ec13d0286213a20fc41f13aa053c54344ad891608c2223c52d0a72177a20fc13d028626ea1cec26908da099a1cdc3150da1095e17482a6847b1194135423180ba0e8a00bc017001a02120acc5910a850316062871512c503160ac8507047a0c7c062861b0c4a17e42f885ed0c4e2e4c11882570d7a1abc3518497107612b40bb84bd083a40441ba854284af08c40628627047a0c7c30d8b930c4a187c28381590a161af412b8f97097a10746e383750d5e1a8c33390111a09095e313831f0c362e4c1b98f93107605dc6828685094508c624f80c50c4e189430f861b047a141c0ac86bd0d5e1a8c1188f971bdd08c641d817502ee0c7c5c98373073a08c46828257088e))) (q (q (ReplayFast.packedGroup 6 0x32c2a5815d080206bc2cd87eb1e6e1ff40288c372106069c613862918ea330466285e917ca07d46314401835e100466586d9198a18a484144018c7a32420aec6090af2032c5d2882480a70014336815900a6338c0ae86d919b218a464a423b8dee2cfa0aeccd3196e06bc0ae86c104ca306a0aec6c3020e2802029c0050c7a3252002c0cb000a0574029823b19b21abc35e8e9108e6079c64a423b82ba1af4029815d000a0bc417c86c30476145c38d835d03ce100463a81a71ed2389a200c54b02f108ee2a5840080a7014c0ae800502b2032c68486bd197e19b417c82ff047631fc162c2a503463cca029c15d000a19b40ac82f90d860bfc28b86af0e361af424f834d00a634246858cbf047631fc15281a3042609dc3af8b331df21974162405382ba1af435780050af205640658e9100a6153c65b81af0b421fac79b82948a9f10040f390830c5510060bc8cc480a705743578e910d7a145c0028159019611cc200854f198a014c643454f8d861c6c36384c10972181c2088527009a32cc84190a51d5a3b447b3447398ee014c65b440183ea10040bc8c74880310040d38e990fd6389a029c05301c911be33682f109820be425c86c305fe059448c8b5f16b627fc5ac814f0cee2a8c59c812102460a94153803f18c6016c6f78f7e84771fa45ff415d800a05640ae823b19a634242cb8d071942079c63f847308de31fc33682f905fe32fc15281a304ee2ce2239c0310a9e032c2e186c906fa342c3cf86b71d32084c65f446f8d6e1b24685439b984e328211dc15d000a08ec66c839b1a26204c5f8439b8a9615e40658611174a166a11dc411052a1e443f980cb02c208ec0d38e30852b032c0268fc284772fe45fa81e78d8e1b0c104858a82c3152c2a3902282bb00140ac8d111a4632d406586c70d860574293860703ea082464681a703cd05767568bf2800b0584002815d0c16183c65a8c271a3905760ac815d0a4e058400285790cda032c25c86c3098e08ec74886c10b361fb43d0829508de0e6c36c8bcd17aa12845428bd70e062f0c1698b9b113a02e4614439b9a52338c7e98c2e852b00fc14a423b82b2058400286b70476338c3ac862a8477032c17882f90d861b645e684a117ae1c0c1b08bc2800b1bcc0b0866d0bc605641c9815d0b2615e406584cb09820be425c86c30a2e1abc38d86bd1d2208ec1cd85450b361fac79b8051000a2f245e684d50db614343ed87490d5a2c1485284a9040e10e463183fe800b15e4748859b0fd60dac24d84730ac216cc0d78cc70c9600143f24561835e3302239c57906d61b0c5af8b5b122e2d6436d84d50a1a11cc33787db0fca16cc2da8bdb0f11151617882f906b90e6e748860b07350586336815902ba149c2bc836b0196334c0b086af0d7a32fc701803f02fe1af436185170e360bc417c854506b908ee17882f90e39058668881611a16154432b86d90b66183432941619a221b6436182650d6e308465f8ca1184e341c3068107150905760ac86c70d8a1b0c0b281610a8600540bf815d0d6e15843578d110db208ec48e8d07184e420a2b0c57906d6032c36185610a8e15fa2b0c6b704ca05641c9857b184e077466b8cc1184a1ee42a5900e82bb059436286c70a8600540c0815d02b2158436180cb06d615e4748857f04721b2c12e86cd0736309c60b8c95207232b2366c6c3123226dc0d386d90d7a0b3c3d18c8c8aff182c2bf849b13091b2e1c981590af6309c748839b198206bc48c4561802a15840bf46579a0e165e4098bea8ac332842a2c1dd17d505863368159019605942a2852d0ac215940b0839b0c1618346698d110d7a32fc701803f0062195c2cb87a68caf15e481087f68b2f1e842e1837c873705646838cd70c1e34741cbc6bd198205e60d7803102121f4a0b0c1590aca158429685450af2032c0b281611a0e335c68b859b0fda1fac3d08f371fa601446128c3d180600fc0528055005201b45f7416382463c9a0b0c5b302b2159429685450af219b41c9836b01960bc426086c305fe131c0b2816108e2124c0b186f30a2e1af424d849713062f345e38bc90db6136428687dd105a2e845c8817902ee42f48738b6b0b920e6c5e2865705921e9c81b8047072d058e33686c309361b045e68b4d0cfa1b6464681a71a2105862d985650a5a15142bc866d02b20dac06581650b2e2f64685864b0ca61b6c36e86d91a22145c35e8cbf1c0600fc3fb87a71fba05840b189a70d961b34816850c8fef19b417c82ff00a230ec5ff8055014a3dfc07b901b1e160a92329c64b0d8626cc5af8fdd0d922a1440c8d110cf61af415d8cbe8b2f16cc2bc836b0d86166c3f58f370ffa014400287e50c9631046048055203e19bc2f48b5f03ea3c2c0d38c88800b15e42cd87eb1e6e00147e1457f8c1616cc42489b7134619bc448423b8db218344db415987820562109c1a31fa905662ae83930196132c26086c30afe05641098c270c76165c329842504762d3c5a68b450bce170c0f38c8284771b0c11d809d049d18b636c80088477248411d85e70ff508ee0308a1e842715742bf80cb06060be4361823b0d4e194c109862d0d861fdc3fdc06114cd1fde6388cb10d761b6465a462d969e2d342f38b1c8477157406586c70d8a059411d85a70aba032c36386c502ca150c0308872847724142d3854282b3) (ReplayFast.packedGroup 6 0x9ac763846719ca1cd414b908301f10026002856706e2032c36386c5006a3d34029800919fa00b42358fe0805b00240028ec104be33fc0298ea7006a163c68085490c9608e43f688110cbe112c39a82971939002600280350d8e0dc436285671e9a3b0412f804319561af40048d131a461b2468f4009800a0eec0f983cf008632ac0298ea7006a163c2b58c7d038a032c016800901ce151c2e587ef0b3500b606580051d82097c0218cab07761af40f983cf00a631f40e286c3014634a468e85490059028e36c87fb169d014e0028ea7006a16140664035800a31f401a8fb5193900d60028ec104be1aac35f803500a61af41dd84c3055e3a9c1bc80e30b260e4c7e483b1034e320c6438c8d0c1a028a071c0051d82097c35586bf006a014c35e83bb0986032c361862901c6320c68e81a7169a1bd45a740e3800a3b0412f86ab0d7e00d402986bd01c632343648c8881c71afc01a8629000a2dc41dd86bd0196069c5a6861117e5014e00284c31d4e15ac760823901961b0c67f8c7b03260a5c67d8d010a92192c1d9873519ca112c0d3865f00a6203a01ac00516e22faa016c46b0fde172a002c03502b2057400280e319ce00b435b8cef0d921aec67a402d800a03942d4800501ca32e42ae815d01961b1c36281650a86058401689190b86109c4854161800a068c64c8c790a362ff2072c0cb01ca132464c40e599720be417f85810b0a33cc1628c7881c7056401a8e9d202100d6002803501c6333c7618cd881c700d40ac815d000a038c67680e502c21adc67786bd0b0d05860028cb9035e33b40b086291931058606586c3169a2d7c0b08cf50dee12845ad416181962d34361851709361a8c38d8cf308de1512072c15d0a8e0014065861119ea32640f38c7900961af465c80e50d4633ca071c03502b2057406580e30d6e102c68f83ed00620da42a386c302c2321c0af8573034e012c66687ed0fd61e8474c83b70d562e3c2d28b4f1a4216fc33841619fbe09cc14d8d210ade192c2cd87eb1fb60edc33f84710fad038e01a815902ba151c20583b70b2a032c17c82ff198a06bc0b086791fee0a8c61f8c87166209e407141618b2216346438f471a4100d60ac815d0a8e165406585b30c1615b401a816103ba3254648908306d208ec2cf87f305563fc461a86c3076e122c5a788ff040a2d247ee866f196107760ac8161006a0574305854701961b0c11d87a1076e09940d78b4f169a18f41d88031171e172458a81dd043e2fcc37c8b3a84cb032c26082f9196e00c45c78be5079e3e4c5cb423b8ada182c2d9854701961fb43ff859f199a06bc1328c7482c300d42b6815d0c1616cc11d87ed0fd61ff40b082659fc63c220b0c15d0d6e032c14a816102be069c1324295881a3022132c56d0b661aac2a3825d0c963f741db890284bb1034605423b82ba151c11d40358ada05743058547000a032c6678c9904ca37d40658be703ba2f3c7cc8cef04ba00d460e4265806215b430580cb197206bc41287ed0f422e3c5f383cf1f262ff20b0c40d17e90576002815d19d6204c5f3415d9d3a195c20580cb05f21b0c17f8265184e058466b8d1306d205741db8b4f052a345c18280090d5612244958f16860b1b0c5a788ff0ada154c32586d90fd61f9468e85e50c7a2d3214acc2706e61b1c2658305098212e40b285650d5e3cf43168d1c82bb309c0658561034e320c1db85910cfa0572132cca510262f8a0acc26517d200146728e9d19ee3344065881300763e6467d817f0472159467f829504ba307c39181590c96184468086a51a050a560028ce51d3a33dc01d817f0aca33fc4098cfb19a2152c1b4857701960a543648d0307361a8c680439b8aa6192c2b787eb07362c5c47985bf0fc90e6e2e085c9120e1f920acc54b006a1c8c3d085231bed0016002857717d232741c984cb0982056214ac1af197509965f481dd1939056601d81dd1ee61072029cf371d320dac0af873914ca19cc33b87e50b7e2d4a028c35f00a6340a016c6c70d8a169c2d689050a850016002802d04ca15242b8805102b2032c1cd87592106309c2b086110b361fac79b829504c90e6e01682650a9215c406580f99e761682029c0f900a500161328051000a1a8c66f862b035e3322132c02d000a056468686a30735079e31481e6805b00140ac802d1a161a7c686402d800a00b42a58e910d3e337a016c4010fd61fcc79b82ab005a336c2b88c9e805b014400280cb04ca11d42a78cb718360134016810700d1153e132869f1992153c61544018ae20144065840108ea16822a7c04d17bd11d60288005035e1a7c66444018196331c0d785a080a3001435b80510d563492028c0050d5601446588c270d920022073c61100a31af46954005800a014423a86b702b2039c68586bd07373444364839b1a0d039e02685790196152c073840088eb1adc66d86bd19c61b2481344018c1208ee065859a82bb130417c8d7080a708ec5a1405182b20144002805302ba1004650447388ea09e459a4401997e19b4361863d0c52344468486d90d8228041328faa82bb18240ac90830c7a18a468481591a2232fc2bc86d90802420c0d1815d18fd100665f866d0726130417c86c305fe131c61d8493054e11d413c8ba682bb05646138d07193e1ea440085e903ea318c5f5405180a60014304857902b2)) (q (ReplayFast.packedGroup 6 0xd7a1bac015004602220e1c5390a5a177c00286c306e60dc405180f919d6319466b8d1d0d721af43578d071982345c0c9c243210105860468e9480d302341b9837500d2144428b841a82bb0c0c2b04069811a0dcc1ba80690a263a8a034c0690862014a0acc7af19c901a6013801d0932014c2878069022235a475980f705e23de2034c0530a1e0584250849902ba01a404683dd004e0074079824f02b2064c7598c110dea225a0c9c37306e20be417885510d7e0d820b0c053093a1284296853d0a1e002435986b70cd6058418c883a82c30dcc1b885511d66155c6874053811a014a0aec069004e005424e80ce80d314e42968f9f00d205842eb40699f3e39ec087808d07ba0dcc00a83710046057419d8d791ffa022435b80690d7e143c2198eb3001215444c286f5130d05767cf810f011a0dcc00e837506e2008c02984f9084a10a42168eb3013e05742ff86bf0aa102360e1839b011a139c08785651d66064c7cf81c30736023427382f1024600141818193002a008c31286270c3607ac03480888adb1c4c28c4565838613e41cd429589b210ec05c852483bb0d0c254400980120a52046c1c3073602342728193086e01a430d8f9e811b151c046819303860e6c38c85130a1e18a40ee8eb305f20bc41b1408d8326070c1cd85470e320074011808d1af2371c19e809f0ad902360c985470a7214b400e8015004602342ef85730c461fc42b280150a5a14e42ef8023011a353a2b9c19303860e6c38c86490c461afc40b45338a6622aa2b6c37306ea3d222b5ce01034238822b2c0150a5a05fc000846b1a8206846a6446b9216172447b425b89420e6a0e1c79b08d6064c00a802309860cf40e185650111070e2328539032615ac261833d0222009c00a80231c163b4425c84eb01a603146e385ff0386096a2a7c33d022214b400a854f037207ac77781808ad717e40c945678e2a00d22b2c7151b8d14561b1833d098512f63d58ba088d7064c21581930692145423586f70979157637b898688d7064c235837306e211bc1e1887300c2241228ac19306ea0dc423285151ac6186c30e8e2c8a3705fc00045158856064a25ec153118911960a98157109d05ee0bd8fe8881f1bdc3818978871b1c2428c4193871a12f4207851b03263202207c38d069614242078027003a1192207c55d081e0e3437385650a2a146a2b2c6c31d66062c07c837506e20fdc28b851a8abb103c29c852d0bb112f62b2855d081e0e3429c852d0bb24384361837506e213241cd84fb0ace12f475983ff01f2062a25ec5130979159e013801d053e35a22b2c70b071915762ae838c881f0e34207855d8326146a207c38d081e151c3888505067e168c18d8fa08a8f151c4558155109d151e0a88533829621ba207c39b09920e3629985390c0e103c2a3855d071a1284237824e871b14cc296838d0942093a2b0c00503d5103e29985390c0e103c2ae842d0852144c28b85330a5a0dcc1b8815d0ac23acc2d785508ac314e429685d70316328c6bc80f88abb0e6c29985390c0e154e09984c28aa33c1c74f454f800a0c0c178821903d5151e1b983750a0e027420e4523863a0d7228dc39b0993009c00e84c30a120d2c3cd870b08c9130e0a3815710a912f62828373003a0dd40118f3f083511d604786a31dc911be1b9837108de0eac12a43498e0e0d22237c37306e2393c1d68e6088d70dd41b886210c32358a1a4c5050691119614f84a886930d241b9801d06ea008c2fa842517ee027a226c34b2005100608784ed1d650fb619e90c6877f2fdc05343b182de3d4a1cdc91500c2222214dc31905350e4e6d285c310661e3c1eb4377845a0d1436f42c586223ae45d0429b845a0b3413540e38536038c427429b82a6052c4444297867a2b92071c157117100260048eb3021e0444071849d06e233840878111004e00540678c2d089a237c458813710fd00261b88ce3000a0bc417f8027002a0024225844d052e30bc0698269000a31bc1b98cf506e2338c299801d059e1afc68887a3053632f2004c37119c615440028c6f06e633d4162849f06ee0dfc004893f0f42090c3f68ccb0d7e34440d68f8c86ff0dcc67a83711de10dde0028c6f05e20bfc11c82690d7e3444182c1ad19790b160028c6f05e20bfc299801d052e250c13482cf0d7e344448787a3053706846464297800a31bc01380150472091c0698c2e852b0dd41bb8d271a52133a132c3450ce9097e370823d9e26143211dc151118905764bd89850a7214b41ba83770bae170c0c58043099e05744c341f3827e055446b41e790aa051443741dd802a3d6c5f04193821e139c02141619d0a17620aec6f51a3905664768139117d03e607c89930b9224b207cc5c30b8a2492073c33d1aad039634d808e81c712f447340cd86363f5a065c8970df6223a051c5390a6614b429e80a31fde1bd44d840a38dfe1bdc4db406989ca402a029c4f91e21014627c84ce80930c6471440438d8613ec7594037809200bc08181a900d100d618e8ff2805b0c542e284d50da5002601b837e800b001476082f105fe002401683bb047900b601a802d19ed00d600480051d820bc417f83bf10423d92016c03519fe15240164035801232ec00282f105f21b0c232806b0e6a1abc25081af052e0142016c59500120014753856b1d82032c17882ff0caa) (ReplayFast.packedGroup 6 0x81461d810304ea1a6c1638d0a827700cc01b805f18fe001465f8c6103520be417f819b1a1a04ec1028c3b054614a209dc037197e00cc02f8c7f000a31840d4804b005e339c0848fc680bf130417c805f1ae232fc02f82f905fe3fdc023405f83ce016c0b3805e82031d5412c86af1a15017e65f80470202017a023c00518c200bc0d486c3008e18f428b86af0e36342c084834d04860b2c12c4101800a0bc417f813b020211b4134804108ce034a080c00518c232fc17882ff04ce040209dc00518c232fc1789061014a04068128c2080bf0024673804d000a31840d484c105f2334c2a88367184202945f58039005201b45cb405784ea0404516404f800a15342a48c6a808f0bf467b40378d7a00ce027803319ea0eac0028c6f006e15347b88f8c806f04ec01b4033806e04ec01b81591a0600dc02b805f185e00cc3aa87ed008e34ac2058d2302e60fac5f941738ade0014637854d0d8e167478286091bc6347202fcbf300ae119c1f083eb1a0500ce0028c6f00661adc694405789820be402b8d03081a2e5a027c04f1a21015e671804f075a3442027c6bf006d011e35580379996011c02b8d11006e013c0028c6f0a9a06a401783ab1f1a1fb43aa8172806f001463780571a2215340238037199606a4695856f0386017c67a83ab0cce3e3408181070fd631146178f37014a066480f41c380ae34ac3608d111996001463781a9191a084c0cd875d075a1d5467186ef08da30ba02fc0471fbd015e0e18047006e332c0028c6f035200bc3598d2904b21d4c74c82131e063232023c04700ae33d43eb859105f20bfc256869080af002402381670d8e1b1402b8d110b0a017c2a1417383e605ca02bc00518de332c0848666808f09cc665800518de06a401782f905fe323415282a3040a08ea01bcccb000a31bc0d4802f05f20bfc01b8273008e015c64682a300ba08ee67a87390eba1d5412c8d290d3a07cc8768d1080af015c607405f9996001463781a905e20bfc2ac855b1b5234a477882431649011e17c82ff054a016c15340379996001463781a90982131c01b805f00b633d46228103008e34ac2498472808f017c67a800518de1a9c3338d10806f00dc6958047009f3c5c67a4047991a15f401b8d2b1996001463781a9005e1a7c69482590ea63a640278c4500aa303a01bcc8d008e332c0028c6f035200bc13b8f570eba1d5412c8d29006e017467a825b1f8900de665800518de06a40178c8d008e3d5c3ae875504b234a43b082ab188a00dc12d823b19e9096e7de8ef08477016460741f3800a31bc121869f1a51079e2c884ac83871a9c695419b85f20bfc33682a51e65056635f8d108277001463786bf035a3442071c00909ce13e404980e305f20bc425487ad1cda0482071c00908520f1c273810f09f2133c071807f1f0a04560548eb501f30ba409040e389ce043c1fe83f903362012065c2fb05da099a051c16f039502364ea89f5027626ea029c009022a2f82021c0111f45009e0138a89029e275a013c13d028626f200ac7c10f6d0026004808d002a0e6c264840e802b0234379800906e6009c00a83711946014c289850f00863acc17f82f1000a128424e80a30aa21acc35f826901a6048406586f90475032e0048ca300a6144c2878eb305e20054013808d0de6010c24e837306e2128405185510d660bfc00286bf04d2034c0908532814700244c386f912bd0236046839b0196139c087800901c621bc0f984fd1d661284046839b0012028c4af40e3811a0e6c06584e7021e00240aa81e709fa3acc07188730147028c28b837e81c7023412d40cb8012151a046c0090f35010e046804305ee1482051c37306e20562034c4b909821462011c23d195d0026034839b0986008c0048069073611940ab8e850992032c44b8069073613c443c8023111e002418d85390a5a175c2e18a6110c208642a786ec803b0ce400e409f859a3bfa044c33d1b8d008e004821f0e2a002418d80690a2a0e6a004c00900d2038a00ec2cd04050026004801d0e2a01a41cd81c3002a008c04484c3063a009c00a829701a6382a00ec01d0013028c03481c30012100421384ff09450076034839b003a154c111401d863a03e40e1831d004e007400a802306ea382c06982d30f4a0d7419e809e838713ac08780690736130c0048541004e00541f64193833e06b470c417f8fea15ac0ce8f7681f302341b980231ada3d02051c0a300d20e6c046837301aa130a051c0a3088e005401180891a9d028e07c80a308de14f207cc5bd011a05fc07c87150c8905fe07c80150a5a05fc000801d014601a41cd834908d6070c032855c814714b400a851b06e20dcc1cb85390a5a0d7c2ed806901f2028c7318e551cde1af43578e43032639d2051c5390a5a176c05143978d7214e4296835f0bb601a4051c39b01f239e426480a286bf023429c852d0bbe1c5431f41c3843a18e47758161833e3852004c4c109721b0c034816103861ae41af80a30d6600220e1c1c300d20e6c1b983710aa2055c43941c3885e05840e180050d8601a429c852d06e60dc421a85d9014633ac6328cd71a0e34742aa8396885f05840e1842706e2070c0b083730aa2248c2e2842b1309070e0b080690a7214b41b983710bbe070c1ba8bef06be10bc2a8853d92f61724491435f85e20be431b863b0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x103e2078013004a05ac0b2849d0d6e2c9a2a6c6ab0d3e09b22a4c1510a8d14b60b382cf0a5a0aa22a3c1551095150e0aa85428a8b08ac87e454382b6221213bc11104ed150606c8478850313c437141878366179c0c342778d860d2c75e42758a8209d413b8daa84eb0a0413a8e008a83388c13a8db08a7b059c0b28de11726389229cc91302ae215a237c15308dd111e0b28de080df067c70040678a5e004c012853f00de1c5c24e866b01a6128429e8f0d00ce14e4223406780de127438b84a10a7a2434033897c8a7302e4031816702ca240432e85388a7b14bc0098ff50a7e19ac0b3816510c621ec43888570cba0dcc43a837b1c22067c6f5437389ca0dca29ccd87033e3622299c13f11d114b60b3801b004a05ac07990bb01ed14a62e48c9a8a4b20cc41b87690e5643ac16f835080df01bc0b381650d7a1ae45c0851b90ae055447d451592c2055443a406f898613e42738499021e004c012853f093a146406987c508920484178832300de133a261c4c9098621aa264c1550296229a261c151109510be21784c311a513164b886f512e9130e0a88898892711bc09c84738b8a2322237c5c5114111ae384844c880319dc20044658df21c044da44478296229221acd9907523652217c1450272229a207c013004a05ac0b2826904ce19a40674401845644121f6c1e70fc5041e1f68db7020e35fa1f6c0fd020636421f3c2151bd2079a1cdc4d90f090e5e1a3880c871b0d1c182437fa21611d21b3c367173e0554525437589f60e321b3c36715ea04fc525437389f210a428c436792aa0d741b38ba886bb0c742738e7706ba04821b8c50703333a3c844819886cf055c525435f803e0064152435d9ad20bfc647434989f61c4419f85a2860b13f4406800909510c0e30085fb006509d613c82751c0909de6d882771b4d0bfe036803900110bf674782e902450bee3468c5085db16dc2c48032859b1b0c1a58eb481c710a408783c709f213942508499005e038c267880d1f2e209c0568343216d0b2e21d84ef08f10b1e17f82f1000a099c3354009801239b2155c0091c690a960048d6e854700242624299801226aa139c009159d0976004903684b70024867425980124402123c0092125090e0048d84847700242fe421380123d52106c0091a0908260049084840b002482e4095801202520f9c0091f09079e004901a834b002414c419b80121a4a0ccc00918e505e600483e682c700242e7413b801217ba080c0090d1d015e004900c809f00242e6404b80123b7a023c0090c3d00de0048f58806700242a14029801200a2017c033006e00bc023804f00ae1abc02586a30201012e01b802f009e012c09d83ad196d04ee025804f005e00dc023803300ae3c1c09d82f90a2e130420685ea827700dc01780470066013c02b851700963c1c20582ff05f219b4152800505e209a40b983030996130409d835d0c7a10e42068dc51d0a088a09dc6030419012e00282ff05e200dc1348033005e011c02780570a2e05cc17c84b90d460a94080813b02b204840258a9902a62caa0acc4671c2504ee26082f90952056476d813b18e9040617f82f9054a0014178826902e63324645810102f22c840b18ece82f30eac6794163840a097202bc173000a0bc417c86c305fe0bf402b8205095a122c15285271f9605c413386af00962c845968b290cee340202bc6af18f60bf40b98fcb000a0bfc178826905f20a8c78b84c10952015c76d8b2100960104233817101a6149c00c83a30932056202bc00505fe0bc41348cc91886040402b4159966e051c56c4101800a332463682431a49017e7508a4f02962aea027c037005e011c0b98033009e2d2c0ab89f6809f27dc0aa87171675011e01b804700be00cc357800505fe0bc4133804b09720484556814b1461011e0198037000a0bc417f80470d5e09a2023c033006e00bc0b1805f03321abc023804f000a132c26084b9098e04046298c5502f220ba080c19b02b204040d6862a833728c40848cb9060a32da0ccc2f905fe01042338ff50a4e3bf400c80a51dc61a8c153405f806600dc01780470b2a001417884c10d860bfc263805f05fa154435785170c7a09a438d86a3069a066c00283ab197231640cc8c1d02123b5202fc033006e00bc0238595000a0bc417f908305fa145c35782690a8a017c0d24163806e011c26584c102c608246744163806600dc01780470b2a0bc426082f90d860d7484181e70e36058c3f486251d1e0bf412741e7800a0bfc178803700661abc134802f0a2e126424e82fd13ee2d245a382951649070e26c852482c700bc0198595006e420c17886af000a0bfc13481631e0e017c592416380661c4c0178595006e420c17c82f106ba001417f86af04d21a8c18184b9034a012c233804107c23fd47df85270c8613341f58163054d0696591815b1655066e2338efd094602942494199800a32e40d58c5882e700140cc817318a5066600281ab034a312a0b9c1ab034231d20acccef048632e209dc2791861040665b824319b500be01786b90065017e0028c91189e090c656404b800a012c6298c6b048a304a025cf450486091c60c402f805e3282023c2f905fe1f5c2458ff6805f00146308037197e00cc0d4802f00be31fc025813b008e05646868f5702021d720accc7f000a31840178cbf0352) (q (ReplayFast.packedGroup 6 0x435a0afc169033a1c540d4815f05c622640a5885085c704fc09c884a835305a40ce815f043a06a44658147106a24d20d4c169033a057c10f81a9119204fc42d41a98722067418e816902be0d5c7bc88cf030a067418e810f02d214fc297853b043a14d4171835702ce05946ad8bf503523af41a98d648723067418e816902be14fc297853b043a14d4171835702ce05940a3813f1ef20fdc1c88d5a87ef05a40ce853f0a5e14ec10e853505c60d5c0b781a907ee168c169894687ef059c6b28391830a219a1abc8c7028e04e44898835113d057e0ce81690e1e057c0a9815710960cf418e885711261bdc2d0415f82d2067410f853b0a6a14bc29f815f02fa249a0afc16902be2b8448980611109057e0ce81690e1e057c460814b1125057e0b4819d043e004c0108085043a0d5c0af817d12690d5e19e81111d7a12e47cf88b5029622120afc3570632057c0be88b482bf13840af817d128d057e0d9833502ca057c69e816f02fa244a1aac4d5097906760ce8542833f0c7c5c1419d833a15241498168833b3e040cf84e702d213f40ce856c833f1324435419d886205a60b4819d12e20554445419d82d2067c0ce89a8833f055c445419d8a6605f638b829700cd05ce39884ce82d305f40b98169033e05442a383231d0a0e440ce835487231c6c13b855286ab05442a386f31f0209dc03387870a2a170c2ac419f82fa1bcc0b98169033e24bc1aa83231d0a25842e184dd0f1625d413b87090aa50d560b484c2833f05a40cec1331f0105f60b9816902fa06742b58549114e0c5c217813306aa178c0cf4355811e15540cfcf2306e625820cec16902e605f429d852f021e0c8c74285d7033a029c0ad80a712c2170c68e85611d790676297853b0bae043c0ce80670f0e067c2e18514833f347475e8f81068e09dc2ac419d92c2170c4b0852f0026019c3c389650722397c1bd84a112b905f637f8447014e019c18f82771f0105ce11481698a7614bc0b4835906320c7418d85d902fa06740b987e3011e104403380a70dfe11bc73c417386360c7418c817300ce029c29d85350c0e14bc2ec846f1cfe054c2a7419d826605f6297853b02d20c6c2ec801300420c74042831906b205cc2498d5882e71bfc03380a682d311cc11184c506aa05f475e802f0a7614d423981690c0e05cc48d88f90bce067468981e317e106762e18909084e33f20b9c47306aa05f475e84c1098a11940b4819f005e132c25c853b0a6a181c0b3856502e616042b7819d0b860fdc4ca85e712650fde26584c10972109c20d83f7192e33da2b7c53b0a5e059c0b285d703c6109c1fc841b192e2e022b2c35b0b41067e46588ef118e167c1ad819e82fb1194088856502fa231a2b2c4730222043c23283550b8623642b7835b06e615922b7c111118e232c1b0859f0e1623ba239c4650a7614bc10c85d90ade0444239818a8adf14bc29d82190bb211941aa84c502ce3af42b785a5033a171409988c8833b1614641819d1981169609988c68adf14bc29d82190bb20d6c0cf8d1d0b8a23d2232c465028e04fc442446588ca0d54262852f0a7608642ec81270ade3af4250802e8adf043c249818a88cb049c1aa84c50a7614d4297853f05c611940a3856f0b4a1c4460681688b4b14ec29a8607027204fc2d28ebd021e153c60245a5980e179c449456f8a7e14bc29d81270a6a0b8c61181691d7a181c4d685e7180d1196232814712691196232853b0a6a1c4430381391146043c75e84c1099600bc216842088cb0d840a385a3014d0d56262853f0a5e14ec19e853506760b8c19f833908ca0d542d285a902ce233c463856f119516a62d485e71af516a609f885e8b4b059c4ac893b123606146b344c58a7614d429781670a7e1bcc37a86ff014e168c1b08339067e0cf419d8959098a0b8c48d81851aca0aec44945a385a6019a0cfc167033d16860b381111d7a067e646819f038d167e29d853502ce059436b86070bce160475e8cc3190a067463345818b0233140ce8c868b3b13f421b856c8b2f1c0c37b897480df059c0b2806f1b9d164e7d881950b61114e26d80bd08a510fe21f88148b23172485a458f84363aea2c6c011001a03da2c5c1ed1d820fea046c08d0b162a1c0a68ada8b1704dc0a08a9a84870b3c121440f881e019a163c6c5058d0b3628482cc852f0c6414b435f80220d7a04fc339013d0dde16783768b0f13dc356436786ce2ae217dc70905f50576178815c8b0b00146324581800a31a22bfc005189d071e0028c6e805b1bfc016415f8626071a005c15f001515f68449016851b0cb41464341926241d2121c34104850aae19082aa83bf077c42c4259868a09622bdc3170cc1081618a8ecc834b0b3c0d2416b82d608122bcc33f0e16400a2bbc1670ec5150e2a18f6b12d515ce463813f10ad05a60b4816b0d860cfc18344c592721bd449d44658a7614d419f8f60888f119426241a182ce111c70381a11c5d15be2f381851c3915862a98347069615822b5c98b02b6394a2b2cbed02a6051c44c456192ea24bc4b8855d89e229822acc34d02aa1454449885f10f6135c3c5888a8a6714cc445455788b61cc22aac971125e179c4ba45538aa6234c0ad88e28aa7051c0a2896a8a9f228c45d85e71181153637b8c5c881f1c2427d854d0d12103a2a6c013004a059424e80cf0a99) (ReplayFast.packedGroup 6 0xdac28c8e4f09ca34646a5429b816a04dc2378141089612841b4836b0536323c1c6895b07ba0d741b98f1f0822253c4ab8f9d1c9e170c3748d191a9d0e3609b814121560aae0a58894853704dc0a088f111a213ec3a14137828202d41b4836f055613cc1c6810b09b60a743de813708260974228844f01b219dc05880bd0caa35a4468829b119904de1c682ab09e602d426d810b026e0a743de811706d20dbc209825d08a20364070866d08b10e3623783730556050405a838d115a068446d82a310ed0e361c682ab09e6050405a836906de115408683d50f661edc3e487c108e6139c6b080b108a111ce0a0836f06d6226c2a08d6887ab0da41b683d488ab0e34155836906da0a743d983d4871b11bc0a080b509ae0dcc45681a111b604fc43b42ab88de050405a8499055622cc22a847309ae0e32239c49902820684470810d08de0da41b7836d09621e3c1ea838d86e62622155c38d016a136c237849906e60aac4c4438d89320c5c05a84db08de050427b88e1052e0dcc4a28989017a210c1c6446f8e2e050222cc141016a213443480bd003a2192216c66d04b9077605b888082830504436814103ba052c454429d86de0db4279878883bb02d41b4836f08b207743e5834f04eb136422841dd893205044b4827512ee13cc1b7836b053a11e446a80d901be13f40ee427588b202d424c814112d20da41b7836b085a23541a58fc10fc603641ab891f09b20c5422887bd0f821f24418847d0cda09d460089730de63aa222cc4e7016a050405880b919f224f2216c0b5093205041518968816b0504216849d016910be1b9899684bb0dbc1b5825c816b21f424c84a112fe10bc4ce8459115e138438883dd0216266417d895101be0c0c27a88dd191e35a414b835d06e610442c6894101a20e2c05a843488b310bc18e849d133a0d24388833f1f41111e28784e71ac2043c36183dd080a105a217c141085a10bc22381a1093a22ba223c447085e115438b836f06d6116446e889b0f0e0c744668f7910a6234406f833108021e0423c446589ce3e7222cc13f093a21f2223c499088d115624c84f309ee22cc0d088e0888f12744cc442f885e042c24c849d133221f4279813711ba35a406c84e1060510be0a0842d893a259a0eec1dd1299104e2798302881f135c1ea8015802a11421c6c36906da137c1ea42ab86d20dbc1b6810b05550c0e1b7836b06050d763f1841917450c163798372829b1bcc0174141860a05041ae871310ee053457088ac86bb05043898dca828305040aa814510a50506182814102aa21da0a0c1410e02038c1c64141860a2644446814111d60d741f6c3730de6038a1f4c3e11a321cb20f3c3230bc201dc090807d03cd0e6e1b4836f174219747a140f981f212a212ec25d1a350d761ae88bc860b0e340aa8305052622321c6c15502a221321b8c38b0712003428f435d829a22321abc4e7064617841a9c20d02410c1618584dd0e020da41b685c31f723692181c25d0f9611e217fc7cb05e30d3c22842ed8e32371a171c4fd09ce1462155c41307a90a8e27a810d06de0db41cd87cb053b0dbc1b580dd08f109de22a84a708b109d6282905e846739240d18e18807706e4175823303d6163c01d802084db0cb4547425d86da0dbc3c2425b88521f9a02cc0590fa9096656086f51585091e27e817d0951090e1f48b86822b141c1e384ed0202045417c82f1095200240904115821e0454267423b8646048a0c4c80710123a1c4168188842704cc12740a189f210a4050401380260dc2106c01305fd082600982ec83e7004c18141e780260e320d4c0130609069600983ec8333004c0cc40e38026038a0d0c01306b900260098008833b004c155419b80260a8a0bfc01304b905f6009825a82f3004c12c41698026091a0b3c01304850596009823a82c7004c109415f8026083209dc0130411025600980948203004c0f940fb8026079a079c0130349033e009819a80df004c0bc40678026058a02bc0130275013e00981008097004c02b40478026013a019c013009500a60098046804b004c01940218052004e0b2816702be05f4009802102be059c0be816502fe1ae400940218d761fe200dc4b30951004e0af801304da0d92009c26d002605f40af853d0342057c0b3817d02ca05fc29e80130a6a14bc79081a90b5e10b41714013802605f40af826d00de05f40ce82751295004e009817d02be059c00d802502ca0d4c079802100ce05a484e402182fa057c0b38165059e14b40bf908d0d3a3ada009c17d02be09b429e835701f609b40be815f02ce05940bf8013004a127401080ce84eb0aec435426d82fa057c0b381650d7e1fe20d0c49902d103ee00d8025034209d413681a902d20d4c07d82e9053903ee1a9801b004a09dc79080fa84db09d400d802500ce09b4167849901ed09b6033817d02be059c0b2817f0d6609b213ac27502fa05940b3815f0ff109d60d0815f02ce059435f86b30d4e09b4154827500ce252c3818952834305f40af81a10d7e14f21fbc68b1dc90e4619a8e9686af05a45fb81a886a70d141a9417d8a3614e40be85728043004c00d802100ce1acc35f82a486a7124434690710aed0b8e27d851909ce103a0d4c53b0a6a14bc29f81a920ce25aa0c9c1931b9a069c6fd41a98e061bfc4b8419d856e0b0c43341698b2e))) (q (ReplayFast.packedGroup 6 0x1332170c31b05c110b62e183d887b7052c0e383db085e0dac21640598bf243643238059014110be218849d085a2b2c38c833d052e371c55780d1011602e469a43db838e2b441ed86f30dea2b4c2178ac709ca10b41ee8c8f08220dd2217c4fb0e862ad42168297093a2abc5658311056a02e4115865d049a3b2485943db838e0f6c1b681c687b72b4456383db085b04fc54843db885a2b4c17383da885b0f7438885e305ae3b7455442d78b863c8c30982d905ae3a4a102c1b30409104e171814b15790b8e171813f038e12840318b00877f1bd4173437f9a320f8440242e38266071c14981c703422de45dd83bf0de61bd4171837f17790efe0d08bbb077e2d9c3df80e317690efe0d084e706463a1411d8121176a01dc03e84dd0b8606a43c5834b1779071e0e383be87cf0c8c00941c7838e055c0ad8a54842b086c0dc8323068e04442f98f2b20da015c10a83e7012e02442098ea4884f0f3484b441389720672207c13314490f6e0998aa8850b08ac14241c7838e0efe53d806116ad071e0e38133077d071e1df81c703ba055c0a989cc873705b42b441c7877e055c5128a7f066a13c437b81c714fa179c5308153073617144e68a6b07ab3a1450841c78dee0cf438a8153139a0c741558289142227ec51b87bf02de29ac0e3911087a7422c0b143bf877e29ec09f8b0c877f051c0ab89e687670cfc3858ae4875f1974649439b89e21bfc7cd41dd8e1607721c0cff91dee016c69f41bf837e0082123cf0d09ce043c36184fb07ba0d245838405088e3ebc267406d89ce39dc09080390686091c036880c86df019c01d4011802211221b6c71706e50dae272843718290da62d687d486731c6401a42f184320b4c3d242e1843e1c5487a42db86161c0479141379dca10641f140b5826e054c05a8887029604da14ec33d0a060b84073429b884e0e02143c3a104eb01e403f8020829306cc1c841158126045209bc137053a0a6c13a828702ae05240a3885282931bdc278850302b621b419e80e705464224254887d01d60524432816310ee134c16d428782ae220213ac0b5053a04dc4cf80b5110e02d41b4836d02aa25b418e8287125204fc472850301ce0cf415184a913361364178812109da26342e483db0f6e1e3c3e0883304ea3fb405c86f3052e2522178c4d9016a0da41b680b1041a09d476987c3131a1e3c2e483da850f02d40aa896d05e202d428180e7067a0a8c254899b01d60a1c3798dc7014d0a1e7428287016a0e6c165894885cb0e5424a802e84eb0da41b7827485c3083425442db90ba0b2e843810080e701cc1c6429b853a04dc05a829b05960b6c4cf857912d90b6e16d89690e1622040a181dd11c10b6e2bc815710d90b2e05a815b02aa221a155c715043e37ca14dc895016a0a6a153c44501d6030462d429d816a22dc0ab884c850f02d426a82aa84bb0d1c07d812c829313641cd4137816a04dc443884d09aa02d444384ef08e20dbc1b5836d029219b423b87cb04ba22543c2810d10a60a1c379870303ba21b2143c36d06de1f2c3c2810d10a60d2c28482e505b60b843e88783105a0ecc844828710fa0a8c19c42878da2195406c866d0736219434688691262163414382af0549097605a8887029219b412e4149816a221c0a4829d112a097637b825c853b02d4443836b06de052423b87cb09de0da41b68785021a33c466e83af10a5052605a888702921bcc37b86ff112a1c7c4464149853a22540a488690596036415342cb816a221c277836f06d60ecc23c80e10595052614e8895016a221c15383bf10a60524436831d22050efe06c8fc111290ece1b7836d0f961e1408682cb9f82214a153c0b5110e13bc1b7836b08f21c943ef850c853b02d4443836906de0dac33b8869053a21f41cd886506420b3c15380d905961f2c1a78451089e02c432a8fd0854f08b405a8887054e00741a1886d0292214a14ec29d067321b405a815b110d0a7605a888709de0ce41d98853021a0a743ed850c87670c74009425d89de0dbc1b5847704ba1c941708ffe8283050440a43af87660d7209bc157026d05062208100826f050405a88b7026e266a1c6c0330e890c0e38d80a6826f02d409b82f1827e2392155c4dd131904de28380b5026e0a8e18e833d033105060a084d909e60da41b7836b01fe041417f847885131c5414b401b867a006c6b04141854602d40a0815711c9050605a814105120a6e0ab89ae851302d40ab83be83bb0a5c0f04141816a055c4d7870b016a04de0aa896c81bb061414440b582821264237813701ba02d44d288b306920cfc14d40b581ba04dc2378141016a077446184e71ac202c4217836906de0db420741dd88de05041a4833f03ba0a6e3558ffc83bb05041a4866d01ba11bc05a836906de0dac1b684d906e63c7c45688bd0b860f4c3d987b70f921f0423e845101fa213206ec0dd03ba02d426d836906de0bc414d41dd816a12640ee429b81ba12640a08137134a12844c0836906d61ec41d78f1f1342166448840dd826e0a6c27a82ab0606037444a4303816a136c0858302855713d405a84db021605042168348853702d426d813708de05041b4836f06d60db414d82ab11e20d2433683731e3e236c47585c307a61ecc3e4847d01be214a155c1370556050464784fd09420f741ae841108de02d422584a106d2) (q (ReplayFast.packedGroup 6 0x14f414b850303c214fc151854309e214b22a1c7bf140a0d54507453f8f7e14da29ec1e102ae14d437b84f109a614ee0a389d68a73054c4e9453782a626f229ac14713d914b63df8a1681bb0aec06e4525862e14b2266ca6706f629e20eac6f503a9044e0899116898b0abc266442d89ba10b21b7c70106dd11de1918534826f122c09b426384c6131221fc6c5087d1136272859c88031bec2ae433186621002173c60905cd0ece18c83b286130c24292440181be10021ccc1ab1da90dbe2e1911a818b056c062436794ee28ec064836686bb012c25440c592c6055c0628a5b03c2282437b82fc818b031422642fd94a21efc50e40759d1e0bd403a82fc818b258c1ae80c507310d7624d836f06ba11dc0f0850b087214e41ccc50b0e361bcc1fb85e302ae056c5288a5905ae28721aec96306ba13fc0f0850b0fc63a3c38d82e90a6e18942128d6d073114de27f8e8f05d20d740f08461083a0e661e68f411ebd0d7629b840d07320dbc0f0835d08ef3c8424b86f308ed0d76285871b06ba14e681f8d428a6f0e64379850b0a6e10e4790849708ed14de1b78d6a88ef055c0ad847714b50dbe0f08220832306e40c8423582a626fa0c8c18f0322014c1834191846a06441b7453581861152299c4ff095203ac080452f9e2a003c7874233846613340d38e0e8a5b0c445594489a03a122228fc52b0a6216ba243c1131dd9000e2438ff91f623bdc0ca80028a371bdc51545158dee280226fc937001e034a265c4cb20fe00ba213c1bb084d0746002831b03a23682244c31f1d150f2625a8dd483e7057c1cf81ee826f122409b41ef878e10ac20d40ef8102162a010c0ef020200820f6c113219101ee1e3841b110607ca010c3c900f6008201bc1ef03da00fc01b42ad8fd208b415643c987920082266c1af0465132613786a104cd09ae35786bd04d51316002907a84ab09541d683ab1c9d12f603b84bc8987130c52682b1147911f607780eb08f9130e15c82bf17110f2601b83c8897b01f40254075896e01d222ac07708a912c617a9089006d07a628183471d1e12a407580fa83c3142c0f08f6703c207a44b18d7908e71af437642cb8dee2bf20f4c1e103d20b2c23984a78a161bfc5874473819a055c0a384718dee27b216ac6f70dfe2c4a165c1e903c2055c0a382cb13b23a140a3815713c6142c2bc89ed07aa2c3c10f8fa48597051c0ab81e903c2276c0ab81470af227b4239849713c907a64b181e18222140c7e7847106463a140f0834703723a3c2548091009601f4843811d047600fc25c81e903e20c1c10d85371cb9078616a833d08e2055c16586f31b8e129c0f084958dee1bfc54242cb82ae11c416a84d5092a140c19e84a901d6039c1518fcf0af2293453c82cb020228f403e822b0cba382c0588fb70566280224ac15705aa125423844a78596039a24ac0e705560b2c7428495146628ec1ea8a18892b13c428182a3092a0d5451144958a060a8c742847314d20f5453b4493856a151216ac15b02ae0b5437986f7089a296a23bca2f14a611ce278835485ab11c4742815b02ae294450e8fcf08ee296c23982d509230a9c8438169020203bc23ec04b08f300dc21344778d16113477287070bc60b5c52c447382ae056c50e89f51f9e28fc0c284711d0a294428183d514b211cc4138e8f01de0bd477b8d65058228bc8438427009511ce7e78a3f143a27d40c28473058228bc165c2a7059511ce7fc904120aa3822238c1331ebe3f3c073833d0af23fe40a981571b16270c4df89d3030a13c42388dc713a2179c37d8e1d08223852238c71513a219442f38e4c88df42a47f5445980320e8a22ac07d0041114632780ad0891113e1678ef2889714ac3ad44479d5611167c887ba8827179c1c8440f89e2008a1edc2751da50f5637b85c30ab9076e0e881db060d0dae2598f388673197485042e78de61bfc05340b5838e016405a82e714d60ce437c870114fe1c3453e4339838e02d402c82e714d605440a289cd01c6279a173c2e7028a279a173c2e70de61be43808a7f17ee29f2173c30b02a2273427383391422178419181e700ee01f40908a2503520d2c53f8fd905cd0ce63df840e85cf0a4c53e42e38d8a3c020f3c4e703cd00460088ff4816b055402c400b816a002a043c1bb02f901660e382e314aa021c19c82e70e320874222805885cf29f409989e708260b9c74285c514210ce604382e314aa071c535836b0672273419d8049146e127417683da86d70b8c535808714aa071c53e85c305ce273409c813313cd0b9e38b833b063a3c347fe8d791ef202c416989fb1422291c3bc8a36810f0b8c52a81c705ce2894043836b13ce0f54209c1391399021e38c8a2507aa273409c89e714d628941ea89cd052e021c24e8a3707b728447628a7285cf0b8c0e38a5514fa0db451283d5139a29ac09c89e709fa0b9c37986f514fe0f743a18297010e178c5238a370d522842173c2d705ce178c1ee8a7e810f0c6c6b48c8f139a289438b8297093a3de451b8a7301a2291c498858d017a021c4fd8ff9030a34c21eac1a113ce091c53f84f707aa20d453e43d58dea179c16b839114d606cc1ea42e385c60f6c2094445886e17e405083b90c8d016621b84f900b10a4619d831b03720a443764441903a3efc773442f843a0cec38c81b905c210c42fc86470b4e) (ReplayFast.packedGroup 6 0x288427381210bc201dc03e81a9069629c42508a5d0bce1bf4549847d016a41bc42087270c2a16644fc40c9819228ca0dec0cd031203cc0de81e314b6296409983bf1439078e3f18fc106ae3f0423582fb0b1a1c2424e8c01011e1f8c20884190d4e128402f838b04a906f6066818901e6078c0a889d103ce0c8c514806d065206f45258a8503f6089462e8a7d092e12441b3422586162114395896f06a1078e079813304fa0a3c0f1832b0dfa05444df8323094201b450f830b09ba0dbc1128393105612ac1bd8e870dc2288c24b83e2851f03cc13e8329051e07ec15885e705b50ac613e82bd061613741b784a1106e0e4c39584cd06a21e1c261428f84fa13f41a18fcf101a12a405a8357057a1bf42f384f307220b640ea427d8e12023c2f182da83c70af40f38a2a835705444e540f3835629440f189df14b62bec54683230bc201f427c84a1049e07ec26e85c3077e28740798a530f0e030c23b8a2f012a0c4487c817b105620cc2f18e870f1e317c216866d078a125c21280b50fae017462e8829147d03ce2e1810f06f6414c1c987b306223a1c5178c5f01e628fc33b84990169078e0d589df14a22a3419185e115f60bec250849d093228fc07a824f14a60fa405a80e106f6170c6d681e31b7506ae0d582b0844b0c2c2168e831b4906ae57d81450942093c24e830b0e020e4c1bd89e483130334147818914de29640a889d103561bcc0fd834b1c961a340de41ab8a8e04cc514418989fa062450481ab03f608420d5ca510b8617743f1834b035604cc50e41ab941207d43df82250de64434715418986161c040d58a0d0b8a09f4538832b026628842f381890c2509f650685c50e0209f40998a2084fb17740fa827c83570b5c0d58a17077e04cc50141ab858a04cc380830b1b4a20cc3b485c30c2e42c418481ab13dd0b5e2ee82d6864f1c2404742d782661c042e1827d844a09f2162c7010f7d0af60a889d2851f033457d828f14a20ac60a289e2851f17742e182b11412277c14786f303f6126417d80b5147e03d40708edd044a36ba147c3150c2e1644250828e8563170c26e830b0e020dbc4198769028a275c8588617061206ac4ea427d8e1238ca0fcc5e702f506b615e8a3c819b06b413e80cd03f209ee38a808883f309f406681ad14da284c1ae86f31e3e2a0c14b8a391be20c542e484dd0366081419a8c930ed61974394850714ea0a8c4e7810b023208fc70d40cd84fa06b453689e91ece0c740fc8a13043e0334541871505c23e946bc8a491472289c4fe8fb314f6126c75f41f9821a172418a87151ef23fcc5248a27065e06cc1028e1b0eca1d243b68f1f03f22a0c13d858684fb06b45368a5701ae3d8c202827d1e5e2a0c1ae8a1314ae292419382b114720b5c62e849114f50ac6193830b05620b141a88a750f2e125c74390de880b295c1a18f2f15061be41ae8a130a0e0f9c74784a914ea024c0be90871472295c37c832b08420b121aec7bf1be10b5e18588450e56418c1a842a58a060d720d6ca6d054a06b40538a8105ae11cc51342d7877e1c2c54141ad94da2a0450980a70de60c546d28617106627f43b481ad21610a9620a840514da289c06b83231ec60c0c05386f314ae2a04284834b1f821f8c0cc908914ea0b5c2f1908f07ee3b9434d868d012629242c680c9054a28e2210c2bd13f91016202841582663d8a202ca27142629b405386f30f7d0f8e50d867714490dde38c8088867313e421885f90672108218fca17147a274c7628a78856f0c7c15b89f0863f27cc15e8a2c85c7317405a42ad970e1a5c324427d8df24162132c9b904fa2762131ca61094a1e2a123c34909f60f74361810f09ce091c5838405090106f6384808f08d6139c0de421182660bf20fdc1eb14b61c0454241eb8dea1be452c41bd8a120d2c36187e3082a15f20ddc77f03f5067e284834b1f82422483241798b8a00b47c880a280cf0b3c116811100ce067c0de904b0cc605e20c8c3191ef105de06f86771d5d05763c08eae80af197488a403b84360d0c1918111037200ea027c31f02220d0c167822d1fa24394134904d2096098c0278056819f1a341bb8265205e3b92033c111033e0b3c033901c810f1eac87c40678d860c7c6f681bb068a08b4088904d02ee05d4067817d1dca0ab41f14057810e118a01dc03b05c6174c033805720e5025e167822d0686080c83c80ed01d205f408084788077086c0dc83430646043c2c781eb02ba01dc0c883070422025c01d43e786860f9a0e8c16b0caa0744134409f98ba19dc405401d803a027c021805b1efe43522a9c35f020114b618e89e0818b0314296454382b62822062c0c50266258c0a381570a8615e423845438af2051c0ab89ed028e055c0f0854313ad153e37b8a5a87971c0c52d43398c8e19141e585ab0bbd0b2e38182ca818b03142bc833883f70cb40fd4339867214b60ab849b13f2019452e44d3828e055c4f141fb830a07ea19cc52d0672055c51543398a5a0ce427881e102ae28a450186fb09a515260a3815713b114b619c8157092a15240f0852c8a9307841df85478f7e28522a2c50b161d0ce619c81e102ae146c5158a030a8713c4269453f82a6270229ec9c1027a276a19cc0c50e2a078429e8503052e055c29f853905461bdc50b8a3d067229e229cc6f70a7114fe0ab80c50e2a)))) (q (q (ReplayFast.packedGroup 6 0x1744324428f82be0a62119c3c7085613fc0f783ef073e066e02386828007066c18c814f002a142c06282d30af20a3c38a8fa51ef23d9c12f8ed30dee03146bb84ff08560f1c00183ef0c4608ca14cc6450c8e169c023428f8a160784587827d050f055c4eb427d83661114016425f82ae27b211ac1b3151d07e62158fea833700544b1415d8b8a0c540fc414f802a15220a1c143029e2a2a00ac0150336057400a82d3046a03140ab8153050e26fa11ac157041208d20cdc1571431057600a815b012f055c50e4015833600540ad815d03ba025a0e3c6f71735066e00a815b012e066c0e3815d0413141c18e87ad022a42920e3c157146628f41ea8a3a833f0cf4291419b82b6005404b827b02b6005404b819b05a2057419e85071d1e4224254831d04ee3bec2c680f71c1604542af419b82b6005404b87150bfe05720b5c6f7147905760ab853e812f055c5174015812e0ecc00a40cf830a057200ac0970a120d2c36181111ebe1f8c7e090890642444404980c502fe047400a80cf210e05ac14c81d7033e066c26486b1180100562848341059e005204bc15302b6025c379829702b6054c04b81570a9d025e0e38157138a296c104809714b108261ea828314a23a145044097866a13c426a8209016a09f417e8a0904be19b433b8097147d09f60e781630032141c2158169022a430a104c0c50d0a0a9c0e781d18a0608220e3c31905a6055c0e381d104ee09f4143c33d0a460c6428390a509524224049817f1c163e4c6fc90648507171420041d183a20a244e841d189aa103a0e3c2d30632142c4e9828909aa2a140e881c709de14320e8c5ff067a148c18c81110fba20b40168a171d0a421c53885c303a21b3a13ec33d07a5071e0e38277818a09962768d61053a048a128cc5d147d09363648eb0849317c41e3843f02be08fe0238383214508262158101047e3e3c7cb85d1041100563468014847f13b428183c702021a0c143841c844b2924541867714f5080e115832d0491027e7cc809e83c72e8432e80bd04a106f618781b31d5605bc2e28f8a836f37fc1ad8de6835717240d141a7820a364a0d1c1a7035e068c70b41a79c8e069c70640c995c603245764195814a3d3a0c4c1610f9a43420bbc24d06f61dec3ca827682c313cc0bb415d9c0e065471b40df89e60cc433b80df02b903ce595822b166d03367c48840819305bc56f40b3870a0fe204fc73715fe0ffa04cc32b064901b61a29106802b0d1477f8203205e1bc2005c317045602cc32c82450cb61c8414181b70015003e066806d0932005438c8add002a1c640078a6b14d210ec04f89c90272278c14b8a330cba1e643e38452801f005441a80c9001e0ddc079808b09ba1c6421881330132288c4e58a0f066a042c2e482050366324c3b58e1b0e520a5c08c823f146902661bb8d690e320d34250829702c203441bd80991a6a352439a8b8707160e2434b80011a9e16342b18d4d07321b241688e44801f005438c84311f3e003c10e842f067217e404d8f6d06d2191a007c0150e323e7c21888350356003c18d821f05da0bd42508fa7049e0ab4297837b1ae5003e21881ab01161284127837b1a920e2c1c4800d001e149c1d18460819320d406483771e3e0a2418f40c99e3e062204fc835002b127400a8a6f016a29a406486f5013e272409c89e30e2e0a5c519828f1741027e53786f509e610ec18e81a113c61c5c7bc8a4301c2027a064c01514d229c41ee84fb048e272409c89e3191e35a43a183b30b1a28cc06880bd082210642508a5d071610d200ac49d016a1c5c00a8a7709ae10ec0648a8509e606f40d0829713a228ec292810b0cba02f43cc873d0e821d1c3c487c1106e115c1e886d4837b13cc38b8f1d13d60c747bc8a4b01c209f2064c01514ee1c5c19f84fb0692091c3a183b313a23c7451d80d1191e35a432e8ec5017a163450a8f5d063634e43508360802b1c5c05a822509e600540d0833d052e13742e186f50192078c0ea831b1af226fc7bc8361037a286450d82af017a3f9a00ac0b5044a13cc38b80150b861bd40f18d7904ca298409c89be802b089437a85c309ba1c5c18e8f7901ea3c3405880b509e612841278a61002a27945118a451af203842ee8dc2802b10ec1bd801484fb19dc21d84d71e1a02c4250824f06f60bfc23d42258e2e08940d0829709ba170c13e8a7913a60ac451e427d89fa35a43a1858d06920f7438b8297191e0cf40d0841908221a9c25086ab07160d8412a831b02c1089638b80b5044a062427d87430766170c0d584d71dba0af44dc89bf138209f427a83330cba3f3488942bd89ae04e44ed82b18cba444c147c8390f3109f64dc80e1138508967868247016229e426e85c30876128412784cd002b005482941e38bba022c6ac41bd877e288a0d5c9e50272272a0c4c9d3027227b20b0ca0b138e297c7628a3081e70c5c18a89bc81930c4418b89c080db033403684a1149e01944fa40999aa6346472c406d80da033404c81510526272204cc4a105262a3402f8713093a06ac250837b1e5e0af437c84310266054472c873507160e24000800d0a4e26ec785816080db03340c480f3037a29bc52881511392294427385e103ce2884191806d1486048403b807d03520d2c53886fd019202640f140c980ee11dc0ce80c914d1078e528832303ce) (q (ReplayFast.packedGroup 6 0xc524425f80062a0a128c0031501092e00189ce846f000c531423580062b8a108c00316d107de0018b6e83c3000c4fe41dd80062caa0edc003163d07560018b188393000c56f41c780062cfa0e0c003154d06fe0018abe837b000c56b41bb80062b120ccc0031591060e0018ab082f3000c566416b80062d720b2c00316a9056e0018aa082af000c5a8415380062d6a0a3c00316f904f60018aaa81c3000c5bd40cf80062b52064c00317a503160018bc08167000c58840a780062f2a04bc13f1475023e1ab8fc0810f1b14363802480df000c5b48bb70f7e2dea024c3eb1a3100b600180c8804f000c5b48bbf05ce0c0c5db85dd1b4a185c2c888330b2a0de43b4845d0382009c34d839b00dd009e2e381ca803b000c34a40158666043418880e1045619dc3328e890e961d3c3a687210ee61df40fb828c8027000c58f8b610ef22dd2002c0a70007056c0a98013002a000c0998f188007055c09e89bf0006001400e8f190e2a022429b8d8b004705bc215838f0001007678c808f13921efc13d8536800b00144e984f1137e1354047802313a100567af8013802600542b3813302ae35dc2a2801d005a3a140bc853a803b00741788026805b151426980b309e213540478086802b00b4009c09702ae004c1048003002613b4742831d0f5a051c1e380150856060c14380008027033c00a831d018a02d4024833d033206f419e80c5016a0c740478199002629a43df82ab141d033e0a3825e809302cc7b780c5016a023c0a381bb043e1c541708281019e35da00ac1570092082402481c9016a0054188833d063a06640b2816b037b004c511416b839202d4277833d063a004c53481d514ed0596002801314f101260ab85451ede012474284d3077e02ce0028534812f025c4b18015037e071c0ab816b0c12023c0b280b314a505960de84f102c9071e0de8005011e078405a81570332294c1f38235147e20fc33b877d050a27d20dfc09712c6005418881bd037e3a140ab8543050629620dfc4f102ae294450e81d514b106f60ab800514b5066e1e38f748137043c2fc84ff208e026c0cd40d58856141c08880d50742066a0a0cfeb037e0e140a0419b83de10ac27683c7099607b41cf84cf04ea110c0cd40cf8cee033a0a0c02f028102ce1e384ed0a0e044452c842b0492127c84f802f028201fc05941bb811e055c4f187bf13ad050e1e384ff0996446411940738646115475d400582860a6c03980051ebd06662778165811e0d52039c15b000a059428080c509da258c1a58fc10fc642241fb80eb04ea315c0cc843d00e5066611c8efd08223cb20b2c0050a0a050c1a587e32112024c0b28199071a0c8c0b5819380fe04520b5c08f02ae08442a14165800a02d4277808f02ae0d545294143800a258a069c0a901a500165758004803b023c00e8027828e276a002c157028607740138143002a08e4284870b20e216e42c986a702220c6c19f808f1b163f041b18237000a064a005c32d0015050e0138f1900063c7c0478e8509a615140a389db062205947914027804e07740a1808f09aa14dc16481658bc61c2c52041439e3e054c4e84049828e275c13e89ea804f1c2c78f833f0a0a290480485b90bc619b4013831d0091009e047801d0a1614f4013816503b606ec0de8142811f023c14e816b028e023c125829b059505ae38186f31dba09440a3808f0496000c574408f811e05ac37982db028e0a5c16a408f828e05ac12586f3038e0b5c0478605002905ae0b5800306321bcc7f9416b9e3e092c0ab816a84a3092c37985f70029092e12582d902ae1252125c2d90496055c128424b85d60c7437982d9028e055c7bc803504720af428a851b08e20614155838104020b14186816f188e092a175c2d902ae14e216fc5ad0bf23352092cf991d02049216cc2db05b20a760ab829c85b70b6c0ee82d91e350b6e16c84a6837726f44e189bf137606ec14242d99e3e3cbc4b1428585660a1208fcf991d02047a0e3c6ff038d0b5e37f8aee8287050c79a424b82de06cc196822b05662bc4364824a84af0bac12b42c58dee285a143c25f13ae05bc4ea42778966048a138c3650d7e192209ec00304be04f44e042658b56192212fc003002a276a0aec6f502b90926215824883c70c3c0f141db883e09c20a0c5070281072618e8276800b00140ed405789b2015a0cec31d04c9053e0a78b72800708e4001407b8a0a01ea0a0c111028105960a388fc81cb03940b28ee481cb0594072404984460d8a00ec239003a000c016c13312c5007611c8003026608e4001833b0632051c28582871e32043c16983b300920d8412f8b0f062a1714016882b10663a1c3b4819d016a1534140801d045a1a6c16281c88503055c4ee419d805a20cc3b4882b1d0e3c643dd82df0502178c3c38239000603140ce83c701364012164c3151f050a6e0998014803b08b418c801c837f0f1c14d419d89da0b240ce418f840e063c0df42c5800a09a2128c6f70795059e3408166846b094452d40038006053c00a823512c508f60bf811c846b051c1d9815713da0cd4238831909aa08f44f587151f4a3de410f89dd050e275462e88410ee608d211ec4ef047a41ba15ec6f714990ac629585270d31064638a8190855b1b0c2828422853b1c0c37f8a58800702d40a3800282bf1a1414c815f0b56) (ReplayFast.packedGroup 6 0x52c13e411b828e052c0f040e780da006c379833d01ce14cc0ba800900ea0614169828900c20944007824b0bce07f43b7882d0a3a40c432a85bd091101d60de814b04bd01b6281811101ae0a9c03680c702d204040258e8f079a01d417c811b090501b606b8cf9060613b4007815500d905de3c380d682570e1c1e440e5861e042c0d9878d0e7a1e62053c6f9014d0246188865d017205da036c49b057a1a1406b813309220c8400e82a701c2084403682c50f5a0742036c5c920920812019c0331e5e0a72019cfcf05e2035c01382110c120014248828505921bcc24b849305b5009e304830305921824002834b0a121f8c7e09089004e03a40e286f30c1201b418a814b0bc606fc79182c5082213b413a88831d9604aa013c34b0a12422416481c50c12001437982f1062a052c0df803305b6124c1428163004e01ba019c0050a120d2c36186f3022213ac019806f078e3bd42be4033869614248448fc10fc602441c680330a121b0c088802701ca09d40568ffa82db1824181416788ce06520b2c2b7058228ba0abc2e920ad054e17880c503120b6a0a7c1e1030a09f209ec4b7097d047609f800e8187052c00740ab82aa003a052c71714b1028e8448162812f052c04ac1c109422a940328a968107020c10c814f00c20c6c030821d012e086404a80ab0146047400286f3001e0a3413e85c51da60acc0b78779036e02c42ee83f51ac1028e055809500c2087400280a502a600241ac86f3001e0a3418f85c50f5a028c38587650ed2097c3a48e8710660cdc27b86e1174219b4170813d0186063a0a9c0ab012a018408ec21d000a1bcc12583b1051902ae030821d04a10256030821d04a202ac030821d000a1bcc0528097021e00243c3870b023a003c12f831f05c209f418a85c5039e058c26c80190da605ec1e380951056178c743900505c5053e0f0814b027e051e0ad8009039104f680082a8823b0cec18c822d02ce09a2064c3131d1a0732055c1331ecd029610e80a4812f087404b80a586b6001204bc21d043202ac7cc8e7d1d0200141ac8201014a04740a380cf012e04f405e80c921ba0caa0a3cdc1023a00143798e811cfa05b42e2832b03820a6c86e81f703c6197405e81af1b3d04f669b81af1a6504760a985c503a9029610e8005043202ac1ac86f3040239f457f816d023a068c0ad81330149047657f8f99040e34ba055c21d043204cc7b3816d015608d409f831a81571e1c00286f3062a2c3c2e281cb0ed220cc36984d905c204fc17540a5827208d458190308107020c044c13d02960c22041c0091ef5014e21484e508de207201fc061001d00ae5f0805306020bbc01585bd207500de385800480270ad4115865d1e950026004857903420024009819d001e01840b5401b81120012009c01b00120674007850305460cf484480e71f9e068418e8037014a004c1b086f3007e020c19585dd034e024c0bf809d05fa124c0a74083843a18e43198147061a0e040d581da80270d6c0028ff3028e0b6418685c900260a240a740138172004a01fc0090a060a8c0d0813305b100de004833d0a0612a40759089033a068418e84bd023a00fc6f98d43006e18c424d8438807f006c004819d001e140c1518fcf0342086410f82fd05b2001437984930922053a00dc6d70012039c0ce833d0a0612a40d081f5012614cc041801b007e029410f8005031a07c41ad80aa814b067c35e8df28107002404181a1033a003c03081d48107020c0d98009033a003c28182a3034201840ab8165075e0772041c29701060b4c0cf40838012039c19e853306b63452004c083223e24c405281b9063a0824283834100120472052c083067a0c74052858d00fa09dc25440a58106447c498831d0036029400481c304ed006e0d0801b1c1506e6041833d063a16343d68d3f06d612a2041c33d0eae03a407687e101d203b41ed800f0342020c705845505a214b419585dd034f04240d3408385a2020a055c6b91701020e041820d01da03a41ed800f02123512041c31d010614b404e82230ecd020e10680ed01d20cf418e80831b8e18f43188036810703b4855810f063a083409184b9052203a41ed800f034207fa004c33d214a0024254401b810601dc19e807d054a358400d84b302fa422407b80ab055606e4002870b001e07fe03081f182a605ac0ed83bf02ad02ae19e831d021e07c485284a90156002418384b91ac107c619e831d096613042438d6083870cf4845845480af141c1a182c909523a3c84480d901d2040406b8323210e0f9c22a828505b6047405c843b1936070c02b803f0b7a401c3de81f1018a1db43e481b109e60cd40ff86d91d5d0cbe74280d685073a147b342258de6001204bc283012e2bbc1128ab303422e340aa8a3a844b052c51d400380060892196c00321f503ce00180f2801f000c007430380060c0a06dc00301b50cae0018b6c8653000c83143258006410a18fc00313d10c6e0018a12861b000c5b043098006289a17fc0030e090bf60018b7485eb000c55b42f180062e72176c00317550bae0018b0a85c3000c53a42db80062ee216cc00316fd0b5e0018b0885ab000c57942cb80062bb2164c00314ad0b160018bb6857b000c5d7429d80062efa14dc00316c50a360018a38850f000c5ca428580062e2a141c00317310a060018a7a84fb))) (q (q (ReplayFast.packedGroup 6 0x8d418a81b30472019c00f852d05aa072401690ad0eca1db41364067846a0c540d98609000a019c17387bb0e160b543b281870165019e18e8067036601be041876680cf182400285c505ce0c5418e87bb0ed220cc36984a50ece1c2c04186eb0165017e09f81e080af015c033805e80af015c033817e80af1c5c036805700cf01c403382bd00de0fb4127406f80ce01bc039824f00120a4c5d8407380ce01ca037c06700de01ce03882bc80df01bc38b806f0de6019c5d6806700e6019c12784fd077e1efc5d98b65011e30ca037c06700de01c45d68bb30dea170c131807384262dda038c009049d01be2738067048e13ec40185190a42104400787e3027e2bda033c24f00ce0d3403786f300be0554071800e80df019c0aa806d86e6003a033c155046d015e0a5805680b70aec5c2405980b2092c14680bd05c1016619680b70305015e4e380611539012e19a80cd0dc9011e132842b051d00ce6ec86c91bb900767b180d702ee00cc10a8347003a0c2c0aa80a304fa1424281825f05021be41948098803b0d1c1788013059200741088cf909b20c5405880c7018206940f4825d01f6031402c80f700b6054c0b090c10bc61f2c10b87cf069e06c412681cc8067035c1908f63008e003c0aa82f1002600740918cf9018e0304025845500660144062801b21820162028cfc100aa1f8a019c047001e055407086f301ae055400e82f11ec6006c5fb8059018a0ca40e381850065012e00981231e72438c0b4801b103d011e06b8f6302c6073c00c842b078e05a400d81150a0e42dc20e403ba0a20882019c1610f0241a2012c2cb0012060a00fc2510296055458780cf00120a72009c4b309a200cc06b84eb09da0b6c16282c91ec63cbc062801f050a0c4405c8025068e1e74254803b05e2037c00980b50b7a17240758211043601ca01dcfcf007602d42948210804b0b6c14282c9004a0bc47e780b51936011c2e48210808f3f3c05a805701c1009606f801b0169007e01980250de6035c7b18f2f018a0b2427684eb05b612e425984b5064204cc0708047210e0144178801f05e6012c15380c1015e02d406c806c809712cc25c8f630642421c02882f101c23cbc06282c909d60b6c033812f084e036402580b500db058433b81c70fa21e0c06e406782023d8a00fd0871d1e422408090870642007c11780c1047a09cc0ec81d703a6032c13786b50c8101461a18ded095203a4258404781c20b1410882050366006c3b28c93016a1f2432a816105e20d0c1678e8f2172154a012c0d705920144062802500362be2012c2c909d60b6c27684b9096602d4860829505e20a141908f63004a0d0c6f690871d1e011c254405180663cbc7b1404780e205f2019c04700663d8a023c04709da035a023c0b5008e0a141818225000a12cc06b83211ec60d2c7e080252112019c07b822f018209aa023c22505920a5416d84eb01ad011637986c0807313941e38050804b04cc037402182aa052c12c401b82660084012800f0936006c004806d09d60252010c0250936006c01080f1001201b4007849701210086281801b004203e2012c033003600242818111078e13b4215898f00721bcc02284cf004a110c0c69044808b006c27683c70066008428184c70d8a3ba403c807f0096044c0e84025806617c42f6842b003613b41e38503022207b401284ce807300cc215801b09da0f1c24d8503022200bc06a81ed099e17b42f880258886011c012812b03a100ce00d80090a06044418186c3069600cc1fb813701560f1c27681ed09060ab409d90f7088601fc03d402180da125c24d802106860ba400d8503008a002409780390f5a0452022c34305d22f44004804b0f5a00e6048800e8043022401c80410036002424d809d0d8612e40108303010e15441cf8045095a04b2043c5a70b56021a04ec5031d1e126c24b801b001201b404e84ed001e02567e78091812a055414282db058a0bc411582b50121027604e80890072006c0048503022212a411d8483080e08846a1409582aa0af2044c06d092e2f441524045873e1034043888300c6003a010c02f0d86029c15e401b9f9e006c010849702f1008601080c28037035c0738021001e011437980b908d20c440ba814b0036004c04a85c90331011624981748043039c06b81270222008400286f3008a2e8441881750eee08ac249824b0af60acc08d4045800a1bcc172818880434144010804501110086036842b01ae0cf4281821f0baa03bc010404581ae0cf428184a9008a10ac06b850301d6039424581ef1f2e040401e849b01e6188c12a817f846e052c0dd40f38e2a09c2072c48b00da10ac02283fb0e6e035c78f832502fe039c281812703de3e5c1078d430c46062432e8d510d6e2e040ea814701e603920c4c2e1029605e2022c0d702fe06242818111031a110c0cd828b07ea0114823861d1a59011603680d7067a140c04984a901a2012c57f80448313140c3628189031b17440f98046831312e419e85030d0607e401e8f871d1d05fe21583c70a0604441ca843f049207bc1cf823f010d05ee04b831a81cf01b4146814b0305008625480eb004102de05b828680db01b42bc806d0696140c01980a382aa035c051800e80db01b419e83190266039c1698289214d039e0368009026602247e78175024e039c08d417585ea) (ReplayFast.packedGroup 6 0xc8c009816c80ef01dc03c80c5000501e624d8025804a01de04384a100c501d6215811c80c3006c0014027804e084201fcf630002035a00ec00f02aa000409f806115b5000600083ed0039001e0488006803b033425080008013387c05b8e20800301dc01f800902aa003c02d83030002007403c81628003002400784ed0636078408f828d02de0002009c009002601d4091407780120b240048061038d0006242800080eb00243f18fc100260d4a01fce85007e01d474280090156071a03ac0751d0a00fa03ac5e100ee01f419184e7024206a41a580091d0a003c0f38155167a2c6c5a183bf05262d02038cd8f015e3632005c00b1cb101be1748f2880cf38fc0578e3a80b339540578e62809f03fc6df404b9c72015c72040479cca02bc72b4037820a03fc6c04033813a011a018c64d0d8100560ad80610495002e0578e688007000c043800f0506000c19e850704f6002c2544003801e000c274808706360a041e3803709e60c5400a805f001608942e2911f1ece1e1c01b831b0dd6020c01940158006021c007801708561c540328015063e141c21f82490531005614081271ece1e1c14680170e2a082c13e8015006d000e043831b0502003c170804b09da002418e831f0006005c38a90f504fa3e9401b828d002b00c400a83088007021c01b86d70636003c1e3805f0016089418a84d90b8a1b4c0ae882b0612020c7438c5f0cda000c22780328097021c125834d009e1bcc38a80a30016012c18481351ecd013e04382e10496136c0078005002e013c16f8f25061216f40d9813901920c7c14b8058809f021c251400b810e0a0402f800f001603d418f84f50052092c742831d06360c542e2804d044a1bac037402982720c7a005c08705020cf4099850706123a3c005804d00be0894004824b00960c6c83785e7107a210441687730a3a07f432a804e80170a3402f82250012092c184804b0636024c270831702160364007804d09e641bc2f38413107a20fc0da873f105a1df43cc81192062147417080bb001616f4122827d014a00a416884110102351a032cde50975013e027814e80bf007c0078305003e021c00f800f15f63cc407189d080b71b5c026c035006e1c240364037806e00d47b1831f1e3e00140a2870b059100de01a800f006e3cbc02680050e160cba01bc04d006e3cbc3f184750822003c27687e300b6112c7f58115007a443a02dc00f09da1f8c20c819300f500de06b8f2f006d01363f1800f09ca0dd42088326806b003c12f803514b601344f68151089a274c542870101c5013601a814514b5012e0d98446806b021c12f403383c20a34007831b013e05bc0004031806a1052003c08f000e2cbc15a8b22800f0b0402d400180be001c00083b71ba601341dd8dd10066375c02580310a960984007872f079e0192025c10501fe34ec0258d5c80bf001c000806100be378403382e70866003a033c007000201840198dd707763744018854b076e374c2b880bd0fda1e8405c83cf001d017e0198dd7035e1af46e740078066375c2bf8c4d016e015c6e98dd10002017c6d1873b095a102c2ab85270812103420182dd000e0e2202fc0331bae000402b8dd100be0fac69d405f8066375c02b8dd1001e1ccc02f4033800200cc6e983c1015e37441de8d3a80cb1e8405c405f81fa360a019c001006610c402f40338772160c359902b0d7200cc6f0405f87e2368c35c86bf0d4e1acc6f08dcf1bbe377411282790c96017c6ed86190065017e17382250aea1b6438f867b02d60bb440d82a9108e3c2417f844f058606b2025cd83041a368a016c49d09423efa011cc7d1b92204c76b40178116008c2768d61043e008c18e80170472022c276812500120874058802d03c20c6c012804b0b5a127c26f82268097002418f810d02de020c0d98311055e080c168827c805b087c01180170012020c09f802c804b019403181e08047005c11c808b043e3d9c093811b004605ea00bc01700ea009400b80090766097c09f80b2802f00940c88097043e08740258009067a005c098801b0109012e0418335004a022c10f821d1ece13b402f806704fa0c7c18d8185021a13dc0d9831504da1dbc3ba87210ea204a406d827f00961a140384067827e019a02fc05f0391025e012808b1da60a247b34025851a04fc012408b843e031c04580c30196033c041809701aa0cf426e85c9040a1d943b587c90f260f641eb84ab095e029c6a7862f00ae3532053c6350c763554283801b014e12a42a080b480eb3c7c03a40d5893e0352012c14b0049035638a80cf0106032c06180c7052e0354850800f029605e432e818281ab087c04bc097001d033e25080cc819700fc06540cd80c6003a065c0c7001e052c09f8a86818f003c41a80c5822e04fc03081468187030c00780c5001204fc16b40c582960662061c0c3106a00fc54f40c18b1208c205ec3a50b3502e61d2837c80af0eb402b406580ca015a05bc3ab00ad02be1d48056814f0e9c02b40a589d2050203fc22d00fd028e052801e813b13fc0c6402ba07a00aa04cc61908bd0256247845081230b0c15f82b91641023e15b816513e9022624e85130a1e0792031c06300ad021e1b6800e810b24c42c6808480ff0b3c1ce407981da0d0c0068019027501ce1e1825500ad01c62f1823280cf0c7c03081c8805b)) (q (ReplayFast.packedGroup 6 0x1ae400586b3008e1b240014009970200aa003c02f002a00cc00b8011006e001c004807b1afa003a004c02100ea022c0218ff5071614ac1ef8172800f00440108075011601dc01780150066005c003834309521f64004800d07be02ea006c021080e013a004c015002e0212003c011002a005c04280150022022c0178037002e01240488243001a01ac0128033000e00242c684a91afa055c029800e8013004403a8077002a00cc00b8ff51d360e2c36083df05620b347e08051053d001e74788270482026c17981570b1a439c11080070011004600a80110102007c00980a31f81004e00b8033002a00bc00880290032020400f800d00d6009401e858d002612a417982e904ce001a01ec017006600540088019007e00347fa838b014a02ac034808107ca15f41a38f7d014100a6040803f00d6010423683e11fea3efc2958029017e3f92014c069032e027c1748eb70126034200cc0110102007c00a8018803f005400b86b900b21a5a00cc081068600142544011802e0054008803d1f7e02c401980b5003e020c351808f000602ac0068015002e00f46af807d1d3600cc017803f01623fd4295804506be0064742806f07ca031c02d8029020e095c026805f0cee17145034045807a01bc3e284491fc9007e00f8010807b00f40208090805f043c0888011804a2a32006c06300aa00cc00b801506e200440068fbd1abe3efc360814d0191004602a8033002e00541b880690faa0e8c41185310a4e025c0088171076a00bc163804480c7005400b806b00661f5c5ee810f0222009404640558066005c00a83710d46027201cc01500c500d60828034804b005401240359afa00b40848070805b00841f9802c8037006c4fa813f02962b6c0008a9a8037006c0a281550002275200dc15102aa26ea009ce3d016e3902002c0330172030401c80130d7a019400d8063001e001402e401b807202e40608017007e006a009c03f002e02e406080390036004a015c6f913e9006e68c80bd010e029c02a80c6800b020c0598069014a0ff40218004802700e4033801700fe02e401f80c10036032c04780a7006a02ac02a802b0fd2010c145834300261cc2065c09d0035031e01e83e51fea1ed429581728173005c01c80b900ce01fc06386bd0142006e00d800e818f005c01c80b901660316043841a80ff01ac0b38159064201fa05dc4cf012b0a8404a86c081731cec1b883f3012e1cc4034803f0769028e051806680fb031473840678066019c01c80170b1a0e2c7df803480cf00e400b803d1a323fd42958731007e00cc0338fe5010203d2033c11101e900e600b80730e760fcc39880cd007e00e202bcdbd00ae36e2032ce73016e39a202cc06900f1006e08281091b21000e00180650036016403386971abe00f401a40678006018c67d801b00b2116c0c58039001d0196001801b1cde02dc73140038036000c05c8065018d00de03a808b006d019603a808b0316041403280378e66119c1f583df006e02b2032cd9d016e366a001c0030036031c08486bf00cd000e2ad83bd00ee208401980170d7e0e240d3807d000601946ac40858ab601ec1c4405d80060192027c0750116133c05d85570a560e2201bc04101521f14129402d80ea017401680ce8037006c1bc80370199009e35c8026806f01a403d8fea8037062c00d8037009e0dc4042845b0196033e04384030159032e0c58cfb076a35d2027c18b019500de067848b006e01ec02740378e6600da067c18b001e01ec67d80cf08fe00e2067c18b001e032e03d8cfb0192116c01c40c9806a00e401e8ff50a56149c22c84488037395403b801b00d9031e03d800e803701d466b818b018e041400d8d96817302e472d80b71ca102e602b80b8818f03fc6dd40c5816e399a061c2f705de0d8481940bd810a01a468c40bb810a022c22d80ac817302bc73540ad8042133a016c0ad081a12343f0401b80ba103400d4005805a0012011c023000901b6036800481130224002403980720012029c053000902ce09e800481630dfc00240ab88820012050c0a10009029e12d8004814b113400240a385f6001204fc1a9000902761b9800481370e5c002409798920012049ce77000902464028004811f1444002408b8a1e0012043c4f900090216271800481071c4c002408189fa001203ec437000901ee214800480f3146400240778a2e001203ac513000901be273800480d31394002406583d6013201ac81d00090086002803509320054030802100c6000a010c02f0d860082030c431000900860fd802f0d86008201ac005094201dc002802f0d86018c0078035086e07aa02dc4cf082e034a01fc005005e1bcc034403389320012014cf950009009e7ce8004803f11940024007800e023a00dc48d103d005e24e8004802b128400240138d0e16ea002c013002a052c002401380ee00fa002c005063e018401f400580b6049c007800504be004c37986f90592005c001807502be00cc29586c50886006c032819b09da3d9a00dc005002e17546e380ef030201ba009c25f024e0014009800300ea3d9c00784ed021e13dc09380050136263c18481430636178c0a44013824e3d8a002c0050026000c00d801f00ee005200fc013005100160028013059100160098005069a016c38d40138296005403b814b002a055400f8f63004e) (ReplayFast.packedGroup 4 0x435e803900d90006001807b0006000435c809c8003001c00a800500ae007c012800d0002002400589f5028a2752004c04d002a00cc00380730fae000c0128017001200ac57381df078e008a006c007002a013401980730fae000c0128017151a0034004805d00562b9c0ef803a801b009400d800b802a00cc00380730fae012c0018025002e13145738b810106077c1144003800e00540078013001a000c03a801d003d000e00c8013004a008481980110042004c001800b001d008601380150026001c007800d003f040c0254019802a008401f4013802a000c01683f100090036001800f002a00cc00b800d0faa007400f8013021e006200fc0211871007600a803300061f54007801700de00663b88d7c8027003435c808700f2004600180150066003c6be840300c2004a006c003001e001c00a8057001701dc6be80c3004201d404580770066005c20180cf011202a47d680308007002c0078003000e00540848db5015e36ca005c0ff001d000e0128003206600340198017003200440054019802a000c0068025206601840108033002e0044009c51f01110046203881f003a1dc2006c003001e005400380348017008403a808b00ee00cc00b80950159000e001800700e61ae405980990189000e00a800700e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25654 : (runProg 6 (evenMask 217) (s25654,get4 s25654 0) p25654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := (R u16 (R u8 (R u4 Z358 4) 8) 16)
  have u6 := (R u16 (R u8 (R u4 Z364 4) 8) 16)
  have u24 := (R u16 (R u8 (R u4 Z370 4) 8) 16)
  have u40 := (R u16 (R u8 (R u4 Z371 4) 8) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s25654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1173 u7 7) u24 24),(R (R Z4951 u76 76) u84 84),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1976,(R Z6150 u7 7),Z1976,Z1976⟩,⟨(R u103 Z2830 103),(R Z7567 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z292,(R Z4099 u76 76),Z292,Z292⟩,⟨Z1380,(R Z5047 u76 76),Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z6430,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3024 u60 60),Z7846,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4274 u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1496 93),Z5271,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z6624 u40 40),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u62 Z3279 62)⟩,⟨⟨(R Z933 u84 84),Z4567,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z7183,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3856,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4970 u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2027 103),Z6212,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2872,(R Z7637 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,⟨Z1406,(R Z5083 u84 84),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6472 u24 24),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z720 u80 80),Z4328,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5340 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z6696,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3325⟩,⟨⟨Z993,Z4679,Z993,Z993⟩,⟨(R u103 Z1809 103),Z5666,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2652 u60 60),Z7285,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,(R Z4992 u76 76),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6284,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2888,(R Z7706 u40 40),Z2888,Z2888⟩⟩,⟨⟨Z491,Z4186,Z491,Z491⟩,⟨Z1427,Z5144,Z1427,Z1427⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z783 16),Z4443,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),(R Z5369 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2520 113),(R (R Z6963 u6 6) u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3454⟩,⟨⟨(R u93 Z1083 93),(R Z4908 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z5746,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2743 62),Z7390,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3710⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z4068 u76 76),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1349,(R Z5015 u76 76),Z1349,Z1349⟩,⟨(R u108 Z2173 108),Z6380,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z2975 124),(R Z7770 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨(R u29 Z1475 29),Z5212,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6566,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4518,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5426,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7087 u7 7) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z1135,(R Z4927 u76 76),Z1135,Z1135⟩,⟨Z1954,(R (R Z6054 u6 6) u24 24),Z1954,Z1954⟩,⟨(R Z2786 u126 126),(R Z7511 u24 24),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,(R Z4955 u76 76),Z1181,Z1181⟩,⟨(R u103 Z2008 103),(R Z6160 u7 7),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2840,(R Z7580 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R Z296 u72 72),(R Z4104 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1384,Z5058,Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z6440,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4278 u84 84),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u29 Z1502 29),Z5280,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6660,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z954,Z4599,Z954,Z954⟩,⟨Z1759,Z5597,Z1759,Z1759⟩,⟨(R u113 Z2613 113),Z7224,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4975 u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2058 103),Z6224,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2876,(R Z7654 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6480 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z750 u7 7),Z4351,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u29 Z1555 29),(R Z5346 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6708,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨(R u4 Z1003 4),Z4694,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u4 Z1822 4),Z5698,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2662 124),Z7327,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3958,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1328,(R Z4997 u76 76),Z1328,Z1328⟩,⟨Z2133,Z6350,Z2133,Z2133⟩,⟨Z2892,Z7722,Z2892,Z2892⟩⟩,⟨⟨Z503,Z4194,Z503,Z503⟩,⟨(R Z1438 u60 60),Z5160,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u16 Z787 16),Z4451,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),(R Z5376 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z6993 u6 6) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R Z1117 u24 24),(R Z4912 u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5779,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2754 62),(R Z7493 u40 40),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z165 4),(R Z4075 u76 76),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1355,(R Z5022 u76 76),Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z6388,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2988 124),(R Z7775 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,Z4238,Z550,Z550⟩,⟨(R u93 Z1484 93),Z5236,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4531,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z7107 u7 7) u24 24),Z2574,Z2574⟩,Z3531⟩,⟨⟨Z1142,(R Z4932 u76 76),Z1142,Z1142⟩,⟨Z1962,(R (R Z6072 u6 6) u40 40),Z1962,Z1962⟩,⟨Z2809,(R Z7523 u40 40),Z2809,Z2809⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,(R Z4960 u76 76),Z1195,Z1195⟩,⟨(R u103 Z2013 103),Z6170,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2851,Z7594,Z2851,Z2851⟩⟩,⟨⟨Z340,(R Z4117 u76 76),Z340,Z340⟩,⟨Z1389,Z5067,Z1389,Z1389⟩,⟨Z2235,(R Z6452 u24 24),Z2235,Z2235⟩,(R u124 Z3035 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4291 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5306,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2467 108),Z6672,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3300⟩,⟨⟨Z980,Z4607,Z980,Z980⟩,⟨Z1763,Z5613,Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z7240 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u93 Z1287 93),(R Z4981 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z6244,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2880,(R Z7680 u24 24),Z2880,Z2880⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1414,Z5122,Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6488 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z773 u80 80),Z4380,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5353 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z6904 u6 6),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z1042,Z4708,Z1042,Z1042⟩,⟨Z1845,Z5713,Z1845,Z1845⟩,⟨Z2681,(R Z7341 u24 24),Z2681,Z2681⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1333,(R Z5003 u76 76),Z1333,Z1333⟩,⟨(R Z2158 u44 44),Z6358,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),Z7736,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4207,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u124 Z1446 124),Z5179,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2329,(R Z6540 u40 40),Z2329,Z2329⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4487,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1628 u24 24),(R Z5385 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2530 49),(R (R Z7013 u6 6) u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩,⟨⟨Z1122,(R Z4917 u76 76),Z1122,Z1122⟩,⟨Z1930,Z5807,Z1930,Z1930⟩,⟨Z2772,(R Z7502 u24 24),Z2772,Z2772⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4082 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,(R Z5028 u76 76),Z1359,Z1359⟩,⟨Z2189,(R Z6404 u24 24),Z2189,Z2189⟩,⟨Z3012,(R Z7806 u40 40),Z3012,Z3012⟩⟩,⟨⟨Z557,Z4251,Z557,Z557⟩,⟨(R u93 Z1488 93),Z5248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6593,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3263⟩,⟨⟨Z906,Z4538,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7128 u7 7),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3539⟩,⟨⟨Z1146,(R (R Z4939 u76 76) u84 84),Z1146,Z1146⟩,⟨Z1968,(R Z6088 u6 6),Z1968,Z1968⟩,⟨(R u103 Z2819 103),(R Z7541 u40 40),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,(R Z4966 u76 76),Z1229,Z1229⟩,⟨(R u103 Z2022 103),Z6192,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2867,Z7622,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z344 103),Z4122,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1394,(R Z5075 u84 84),Z1394,Z1394⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6460 u24 24),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3051⟩,⟨⟨(R Z696 u6 6),(R Z4300 u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1527 93),(R Z5322 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),Z6682,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3310⟩,⟨⟨(R Z986 u84 84),Z4651,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1796 103),Z5643,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z7257 u40 40),Z2647,Z2647⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R Z4986 u76 76),Z1307,Z1307⟩,⟨(R Z2082 u72 72),(R Z6264 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2884,(R Z7689 u40 40),Z2884,Z2884⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨Z1419,Z5134,Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4406,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1580 93),(R Z5359 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6914 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3428⟩,⟨⟨(R u93 Z1070 93),(R Z4904 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1852 108),Z5733,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),(R Z7354 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4060 u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R Z5008 u76 76),Z1344,Z1344⟩,⟨(R Z2162 u44 44),Z6368,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z2953 62),(R Z7747 u40 40),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z512,Z4218,Z512,Z512⟩,⟨(R u29 Z1470 29),(R Z5196 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6556,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3216⟩,⟨⟨(R u16 Z796 16),Z4510,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1647,(R Z5404 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2550 113),(R Z7030 u6 6),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨Z1131,(R Z4923 u76 76),Z1131,Z1131⟩,⟨(R (R Z1948 u6 6) u40 40),Z5930,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R Z2782 u126 126),(R Z7507 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3756⟩⟩,⟨⟨⟨Z282,(R Z4088 u76 76),Z282,Z282⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z6416,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3020 u60 60),(R Z7811 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4258 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z5263,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6610 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u62 Z3268 62)⟩,⟨⟨Z929,Z4552,Z929,Z929⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z7166 u7 7),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3568⟩,⟨⟨(R (R Z1169 u7 7) u24 24),(R (R Z4943 u76 76) u84 84),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z1972,(R (R Z6124 u7 7) u24 24),Z1972,Z1972⟩,⟨(R u103 Z2823 103),(R Z7545 u40 40),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1175,(R Z4952 u76 76),Z1175,Z1175⟩,⟨(R u103 Z2004 103),(R Z6152 u7 7),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2831,(R Z7572 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z293,(R Z4100 u76 76),Z293,Z293⟩,⟨Z1381,(R Z5050 u76 76),Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z6432,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3026 124),Z7848,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u4 Z573 4),(R Z4275 u84 84),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u93 Z1497 93),Z5272,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6628 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z934,Z4573,Z934,Z934⟩,⟨Z1755,Z5580,Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z7203 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4972 u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2028 103),Z6214,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2873,(R Z7641 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5084 u84 84),Z1407,Z1407⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6474 u24 24),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R Z721 u80 80),Z4332,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5341 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6700,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3326⟩,⟨⟨(R u4 Z997 4),Z4680,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R Z2653 u60 60),(R Z7308 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z4993 u76 76),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6288,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,(R Z7707 u40 40),Z2889,Z2889⟩⟩,⟨⟨Z492,Z4187,Z492,Z492⟩,⟨Z1430,Z5147,Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z784 16),Z4444,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1591 93),(R Z5372 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z6974 u6 6) u24 24) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩,⟨⟨Z1091,(R Z4909 u76 76),Z1091,Z1091⟩,⟨(R Z1867 u68 68),Z5749,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u62 Z2748 62),Z7391,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3712⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z4070 u76 76),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1350,(R Z5016 u76 76),Z1350,Z1350⟩,⟨(R u108 Z2175 108),Z6382,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2976 124),(R Z7771 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z533,Z4234,Z533,Z533⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6568,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u61 61)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),Z5438,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R Z7089 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z1137,(R Z4928 u76 76),Z1137,Z1137⟩,⟨Z1956,(R (R Z6056 u6 6) u24 24),Z1956,Z1956⟩,⟨Z2787,(R Z7514 u40 40),Z2787,Z2787⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1184,(R Z4956 u76 76),Z1184,Z1184⟩,⟨(R u103 Z2009 103),(R Z6164 u7 7),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,Z7582,Z2841,Z2841⟩⟩,⟨⟨(R Z297 u72 72),(R Z4106 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1385,Z5059,Z1385,Z1385⟩,⟨(R u108 Z2224 108),Z6444,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4280 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5293,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,(R u124 Z3297 124)⟩,⟨⟨Z959,Z4602,Z959,Z959⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R Z7227 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3586⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u29 Z1255 29),(R Z4978 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2059 103),Z6228,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2877,(R (R Z7662 u24 24) u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5110,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z6482 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z767,Z4352,Z767,Z767⟩,⟨(R u29 Z1557 29),(R Z5347 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6712,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨Z1004,Z4696,Z1004,Z1004⟩,⟨(R u4 Z1828 4),Z5701,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2665 124),(R Z7332 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4050 u76 76),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1329,(R Z4998 u76 76),Z1329,Z1329⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7725,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4198,Z504,Z504⟩,⟨(R Z1439 u60 60),Z5172,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2325 109),Z6532,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 Z3175 62)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4470,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1595 93),(R Z5377 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R (R Z7001 u6 6) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨(R (R Z1118 u6 6) u24 24),(R Z4914 u76 76),(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5782,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,Z7495,Z2757,Z2757⟩,Z3718⟩⟩,⟨⟨⟨Z194,(R Z4078 u76 76),Z194,Z194⟩,⟨Z1356,(R Z5023 u76 76),Z1356,Z1356⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,⟨(R Z2997 u126 126),Z7782,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,Z4239,Z551,Z551⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z6584,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R (R Z7110 u7 7) u24 24) u40 40),Z2575,Z2575⟩,Z3533⟩,⟨⟨Z1143,(R Z4933 u76 76),Z1143,Z1143⟩,⟨Z1963,(R Z6080 u6 6),Z1963,Z1963⟩,⟨(R Z2810 u39 39),Z7528,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1196,(R Z4961 u76 76),Z1196,Z1196⟩,⟨(R u103 Z2016 103),Z6180,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2864 u24 24) u40 40),(R Z7597 u40 40),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4118 u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1390,Z5068,Z1390,Z1390⟩,⟨Z2241,(R Z6454 u24 24),Z2241,Z2241⟩,Z3038⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5309,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2472 108),Z6676,(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z983 u84 84),Z4608,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2626,Z7243,Z2626,Z2626⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R Z4982 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R Z6246 u24 24),Z2067,Z2067⟩,⟨Z2881,(R Z7681 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,⟨Z1415,Z5123,Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R Z6490 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z774 u80 80),Z4386,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5356 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z6906 u6 6),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨(R u29 Z1044 29),Z4717,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1846 108),Z5716,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),Z7343,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4055 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z5005 u76 76),Z1335,Z1335⟩,⟨(R Z2159 u44 44),Z6360,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2942,(R Z7742 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z509 u76 76),Z4210,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 Z1452 124),Z5182,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4494,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1637,(R Z5389 u84 84),Z1637,Z1637⟩,⟨(R u49 Z2531 49),(R (R Z7015 u6 6) u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨Z1124,(R Z4920 u76 76),Z1124,Z1124⟩,⟨(R Z1945 u40 40),Z5843,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2773,(R Z7503 u24 24),Z2773,Z2773⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R Z5036 u76 76),Z1360,Z1360⟩,⟨Z2203,Z6406,Z2203,Z2203⟩,⟨Z3015,(R Z7807 u40 40),Z3015,Z3015⟩⟩,⟨⟨(R Z560 u76 76),(R Z4253 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3264⟩,⟨⟨Z907,Z4539,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7129 u7 7) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩,⟨⟨Z1147,(R (R Z4940 u76 76) u84 84),Z1147,Z1147⟩,⟨Z1969,(R Z6100 u6 6),Z1969,Z1969⟩,⟨Z2820,(R Z7542 u40 40),Z2820,Z2820⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3853,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,(R Z4967 u76 76),Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z6196,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2868,Z7625,Z2868,Z2868⟩⟩,⟨⟨(R u103 Z345 103),Z4123,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,(R Z5077 u84 84),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6462 u24 24) u40 40),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 Z3079 124)⟩,⟨⟨Z715,(R Z4310 u84 84),Z715,Z715⟩,⟨(R u93 Z1528 93),(R Z5329 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6684,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3314 u126 126)⟩,⟨⟨Z988,Z4655,Z988,Z988⟩,⟨(R u103 Z1797 103),Z5649,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),Z7260,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1309,(R Z4987 u76 76),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6272,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2885,Z7692,Z2885,Z2885⟩⟩,⟨⟨Z476,Z4174,Z476,Z476⟩,⟨Z1421,Z5138,Z1421,Z1421⟩,⟨(R u109 Z2317 109),(R Z6504 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 Z780 16),Z4418,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),(R Z5363 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R (R Z6947 u6 6) u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3430⟩,⟨⟨(R u93 Z1076 93),(R (R Z4905 u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1855 108),Z5739,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,Z7357,Z2731,Z2731⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R Z5011 u76 76),Z1345,Z1345⟩,⟨(R u108 Z2164 108),(R Z6370 u40 40),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z2964 62),Z7754,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z518,Z4219,Z518,Z518⟩,⟨(R u29 Z1471 29),(R Z5197 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z6560,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3228⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4511,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1650,(R Z5408 u84 84),Z1650,Z1650⟩,⟨(R u113 Z2551 113),(R Z7082 u7 7),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩,⟨⟨Z1132,(R Z4924 u76 76),Z1132,Z1132⟩,⟨(R Z1949 u6 6),Z5934,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2783,(R Z7508 u24 24),Z2783,Z2783⟩,Z3758⟩⟩,⟨⟨⟨Z283,(R Z4094 u76 76),Z283,Z283⟩,⟨Z1374,(R Z5042 u76 76),Z1374,Z1374⟩,⟨(R Z2212 u44 44),(R Z6420 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3021 u60 60),Z7835,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z564,(R Z4270 u84 84),Z564,Z564⟩,⟨(R u93 Z1493 93),Z5264,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6612 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3272⟩,⟨⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z7169 u7 7),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3569⟩,⟨⟨(R Z1170 u24 24),(R (R Z4946 u76 76) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,(R Z6132 u7 7),Z1973,Z1973⟩,⟨(R u103 Z2827 103),Z7556,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1179,(R Z4953 u76 76),Z1179,Z1179⟩,⟨(R u103 Z2006 103),(R Z6154 u7 7),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2833 103),(R Z7576 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4102 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1382,(R Z5053 u76 76),Z1382,Z1382⟩,⟨(R u108 Z2220 108),Z6434,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4276 u84 84),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1498 93),Z5273,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6654,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3289 u60 60)⟩,⟨⟨Z941,Z4576,Z941,Z941⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z7207 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1251 u72 72),(R Z4973 u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2029 103),Z6216,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2874,(R Z7642 u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5092,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R Z6476 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3085 124)⟩,⟨⟨Z722,Z4336,Z722,Z722⟩,⟨Z1553,(R Z5342 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6704,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩,⟨⟨Z998,Z4691,Z998,Z998⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R Z2654 u60 60),(R Z7312 u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3886,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1323,(R Z4995 u76 76),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6292,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,(R Z7709 u40 40),Z2890,Z2890⟩⟩,⟨⟨Z495,Z4188,Z495,Z495⟩,⟨(R Z1435 u60 60),Z5152,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4447,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1592 93),(R Z5373 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R Z6984 u6 6) u40 40),Z2522,Z2522⟩,Z3456⟩,⟨⟨Z1095,(R Z4910 u76 76),Z1095,Z1095⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R u62 Z2749 62),(R Z7489 u24 24),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3713⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R Z4071 u76 76),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1353,(R Z5017 u76 76),Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z6384,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2986 124),(R Z7773 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z536,Z4235,Z536,Z536⟩,⟨(R u29 Z1478 29),Z5225,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2357 109),(R Z6572 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4526,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z5454,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7096 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3527⟩,⟨⟨Z1138,(R Z4930 u76 76),Z1138,Z1138⟩,⟨Z1957,(R Z6060 u6 6),Z1957,Z1957⟩,⟨Z2789,Z7516,Z2789,Z2789⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,(R Z4957 u76 76),Z1190,Z1190⟩,⟨(R u103 Z2010 103),(R Z6166 u7 7),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2842,Z7583,Z2842,Z2842⟩⟩,⟨⟨Z298,(R Z4107 u76 76),Z298,Z298⟩,⟨Z1386,Z5062,Z1386,Z1386⟩,⟨Z2230,Z6448,Z2230,Z2230⟩,(R u124 Z3032 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4286 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6668,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3298⟩,⟨⟨Z960,Z4603,Z960,Z960⟩,⟨Z1761,Z5604,Z1761,Z1761⟩,⟨(R u113 Z2615 113),Z7238,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1281 93),(R Z4979 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z6230,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2878,(R (R Z7666 u24 24) u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5117,Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R Z6484 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z771 u80 80),Z4356,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5351 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z6889 u6 6) u7 7) u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨(R u4 Z1005 4),Z4706,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1834 4),Z5708,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2671 124),(R Z7333 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4051 u76 76),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1330,(R Z5001 u76 76),Z1330,Z1330⟩,⟨Z2156,(R Z6354 u24 24),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7729,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4203,Z505,Z505⟩,⟨Z1440,Z5173,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u16 Z789 16),Z4471,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,(R Z5378 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z7010 u6 6) u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R Z4915 u76 76),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5785,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,Z7500,Z2763,Z2763⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4079 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,(R Z5024 u76 76),Z1357,Z1357⟩,⟨Z2182,Z6396,Z2182,Z2182⟩,⟨Z2999,Z7789,Z2999,Z2999⟩⟩,⟨⟨Z555,Z4240,Z555,Z555⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3260⟩,⟨⟨Z883,Z4535,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7112 u7 7) u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩,⟨⟨Z1144,(R Z4936 u76 76),Z1144,Z1144⟩,⟨Z1966,(R Z6082 u6 6),Z1966,Z1966⟩,⟨(R u103 Z2816 103),(R Z7531 u40 40),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R Z4962 u76 76),Z1198,Z1198⟩,⟨(R u103 Z2019 103),(R Z6186 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2865 u24 24) u40 40),(R Z7611 u40 40),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4119 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1391,Z5069,Z1391,Z1391⟩,⟨(R u108 Z2270 108),(R Z6456 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3043⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4296 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5317 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u108 Z2473 108),Z6678,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z984 u84 84),Z4618,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),Z5633,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R Z7249 u40 40),Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R Z4984 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,(R Z6248 u24 24),Z2068,Z2068⟩,⟨Z2882,(R Z7684 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z471,Z4170,Z471,Z471⟩,⟨Z1416,Z5132,Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z6492 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z776,Z4402,Z776,Z776⟩,⟨(R u29 Z1568 29),(R Z5357 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R (R Z6909 u6 6) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩,⟨⟨(R u29 Z1056 29),Z4718,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u49 Z2693 49),Z7344,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R Z5006 u76 76),Z1336,Z1336⟩,⟨(R Z2160 u44 44),Z6364,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,(R Z7743 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z510,Z4211,Z510,Z510⟩,⟨(R (R Z1460 u76 76) u84 84),Z5183,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6550,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4498,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1641,(R Z5398 u84 84),Z1641,Z1641⟩,⟨(R u49 Z2532 49),(R Z7022 u6 6),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨Z1125,(R (R Z4921 u76 76) u84 84),Z1125,Z1125⟩,⟨(R (R Z1946 u6 6) u40 40),Z5849,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2776,(R (R Z7504 u24 24) u40 40),Z2776,Z2776⟩,Z3735⟩⟩,⟨⟨⟨Z244,(R Z4086 u76 76),Z244,Z244⟩,⟨Z1368,(R Z5037 u76 76),Z1368,Z1368⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨Z3017,(R Z7809 u40 40),Z3017,Z3017⟩⟩,⟨⟨(R Z561 u76 76),(R Z4254 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6600,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u62 Z3266 62)⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5527,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7147 u7 7) u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3542⟩,⟨⟨Z1148,(R (R Z4941 u76 76) u84 84),Z1148,Z1148⟩,⟨Z1970,(R Z6120 u7 7),Z1970,Z1970⟩,⟨(R u103 Z2821 103),(R Z7543 u40 40),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1236,(R Z4968 u76 76),Z1236,Z1236⟩,⟨(R u103 Z2025 103),Z6200,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2870,Z7629,Z2870,Z2870⟩⟩,⟨⟨(R u103 Z346 103),Z4124,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1396,(R Z5078 u84 84),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6464 u24 24) u40 40),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z718 u80 80),(R Z4312 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5330 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),Z6688,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3318⟩,⟨⟨Z991,Z4671,Z991,Z991⟩,⟨(R u103 Z1798 103),Z5658,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u60 60),Z7278,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1310,(R Z4990 u76 76),Z1310,Z1310⟩,⟨(R u109 Z2110 109),Z6276,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2886,(R Z7697 u40 40),Z2886,Z2886⟩⟩,⟨⟨Z478,Z4175,Z478,Z478⟩,⟨Z1424,Z5142,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u16 Z781 16),Z4427,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),(R Z5364 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R Z6948 u6 6),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u93 Z1077 93),(R Z4906 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z5742,Z1856,Z1856⟩,⟨Z2734,(R Z7371 u40 40),Z2734,Z2734⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4063 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R Z5012 u76 76),Z1347,Z1347⟩,⟨(R u108 Z2166 108),(R Z6372 u40 40),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z2965 62),Z7761,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z519,Z4227,Z519,Z519⟩,⟨(R u29 Z1473 29),(R Z5198 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6561,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3229⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1653 u80 80),(R Z5411 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z7083 u7 7) u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨Z1133,(R Z4925 u76 76),Z1133,Z1133⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R Z6030 u6 6) u7 7),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R Z2784 u126 126),(R Z7509 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3759⟩⟩,⟨⟨⟨Z290,(R Z4095 u76 76),Z290,Z290⟩,⟨Z1375,(R Z5043 u76 76),Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z6426,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3022 u60 60),Z7844,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4272 u84 84),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u93 Z1494 93),Z5267,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R Z6616 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3273⟩,⟨⟨(R Z931 u84 84),Z4562,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z7177,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3575⟩,⟨⟨(R (R Z1171 u7 7) u24 24),(R (R Z4947 u76 76) u84 84),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z1974,(R Z6136 u7 7),Z1974,Z1974⟩,⟨Z2828,Z7559,Z2828,Z2828⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,(R Z4954 u76 76),Z1180,Z1180⟩,⟨(R u103 Z2007 103),(R Z6156 u7 7),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2835,(R Z7577 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R Z295 u72 72),(R Z4103 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,(R Z5057 u84 84),Z1383,Z1383⟩,⟨(R u108 Z2222 108),Z6436,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u4 Z579 4),(R Z4277 u84 84),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u93 Z1499 93),Z5276,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6656,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z953,Z4588,Z953,Z953⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨(R u113 Z2612 113),Z7212,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4974 u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2057 103),Z6220,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2875,(R Z7646 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5097,Z1409,Z1409⟩,⟨(R u45 Z2298 45),(R Z6478 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5345 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6706,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩,⟨⟨(R u4 Z999 4),Z4693,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1821,Z5697,Z1821,Z1821⟩,⟨(R u124 Z2659 124),(R Z7320 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z3889,Z88,Z88⟩,⟨Z1327,(R Z4996 u76 76),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6349,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2891,Z7718,Z2891,Z2891⟩⟩,⟨⟨Z502,(R Z4190 u84 84),Z502,Z502⟩,⟨(R Z1437 u60 60),Z5159,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4450,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1593 93),(R Z5375 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z6988 u6 6),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z4911 u76 76),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5770,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z7490,Z2750,Z2750⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4074 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1354,(R Z5020 u76 76),Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z6386,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2987 124),(R Z7774 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z537,Z4236,Z537,Z537⟩,⟨(R (R u29 Z1483 29) u61 61),Z5230,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),Z6580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3245⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z5458,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7106 u7 7),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3528⟩,⟨⟨Z1140,(R Z4931 u76 76),Z1140,Z1140⟩,⟨Z1961,(R Z6068 u6 6),Z1961,Z1961⟩,⟨Z2796,Z7517,Z2796,Z2796⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,(R Z4959 u76 76),Z1193,Z1193⟩,⟨(R u103 Z2011 103),(R Z6168 u7 7),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2845,Z7587,Z2845,Z2845⟩⟩,⟨⟨(R Z299 u72 72),(R Z4108 u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1388,Z5063,Z1388,Z1388⟩,⟨Z2231,(R Z6450 u24 24),Z2231,Z2231⟩,(R u124 Z3034 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4288 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5303,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2466 108),Z6670,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3299⟩,⟨⟨Z979,Z4604,Z979,Z979⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R u113 Z2616 113),Z7239,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u93 Z1286 93),(R Z4980 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),Z6232,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2879,(R Z7677 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,⟨Z1413,Z5121,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6486 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R Z772 u80 80),Z4378,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5352 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z6896 u6 6) u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨(R u4 Z1009 4),Z4707,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5712,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2677 u84 84),(R Z7338 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4052 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1332,(R Z5002 u76 76),Z1332,Z1332⟩,⟨(R Z2157 u44 44),(R Z6356 u24 24),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7733 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4206,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u124 Z1443 124),Z5178,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u16 Z790 16),Z4479,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1625 16),(R Z5381 u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2528 49),(R (R Z7011 u6 6) u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨(R (R Z1121 u6 6) u24 24),(R Z4916 u76 76),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨Z2764,(R Z7501 u24 24),Z2764,Z2764⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4080 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,(R Z5025 u76 76),Z1358,Z1358⟩,⟨Z2187,Z6400,Z2187,Z2187⟩,⟨Z3011,(R Z7803 u40 40),Z3011,Z3011⟩⟩,⟨⟨Z556,Z4250,Z556,Z556⟩,⟨(R u93 Z1487 93),Z5243,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6592,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3261⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7122 u7 7),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3538⟩,⟨⟨Z1145,(R (R Z4938 u76 76) u84 84),Z1145,Z1145⟩,⟨Z1967,(R Z6084 u6 6),Z1967,Z1967⟩,⟨Z2817,(R Z7540 u40 40),Z2817,Z2817⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3850,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z4965 u76 76),Z1200,Z1200⟩,⟨(R u103 Z2021 103),(R Z6188 u24 24),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2866 u24 24) u40 40),Z7618,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨Z343,(R Z4120 u76 76),Z343,Z343⟩,⟨Z1393,(R Z5073 u84 84),Z1393,Z1393⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6458 u24 24),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3044⟩,⟨⟨Z671,(R Z4297 u84 84),Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5318 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u108 Z2478 108),Z6680,(R u108 Z2478 108),(R u108 Z2478 108)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z985 u84 84),Z4619,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨Z2638,Z7252,Z2638,Z2638⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R Z4985 u76 76),Z1304,Z1304⟩,⟨Z2070,Z6252,Z2070,Z2070⟩,⟨Z2883,(R Z7687 u24 24),Z2883,Z2883⟩⟩,⟨⟨Z472,Z4171,Z472,Z472⟩,⟨Z1418,Z5133,Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u16 Z778 16),Z4404,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1569 29),(R Z5358 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z6911 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3427⟩,⟨⟨(R u29 Z1057 29),Z4720,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1849 108),Z5720,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),(R Z7345 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4058 u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z5007 u76 76),Z1341,Z1341⟩,⟨Z2161,Z6366,Z2161,Z2161⟩,⟨(R u62 Z2952 62),(R Z7745 u40 40),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z511 u76 76),Z4212,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1468 29),Z5186,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4499,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1643,(R Z5403 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2549 113),(R Z7029 u6 6),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨Z1127,(R Z4922 u76 76),Z1127,Z1127⟩,⟨(R (R Z1947 u6 6) u40 40),Z5865,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R Z2781 u126 126),(R Z7506 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3738⟩⟩,⟨⟨⟨Z281,(R Z4087 u76 76),Z281,Z281⟩,⟨Z1369,(R Z5038 u76 76),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6412,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,(R Z7810 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4256 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z6608 u40 40),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z927,Z4551,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7165 u7 7),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨Z1161,(R (R Z4942 u76 76) u84 84),Z1161,Z1161⟩,⟨Z1971,(R (R Z6122 u7 7) u24 24),Z1971,Z1971⟩,⟨Z2822,(R Z7544 u40 40),Z2822,Z2822⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1242,(R Z4969 u76 76),Z1242,Z1242⟩,⟨(R u103 Z2026 103),(R Z6204 u40 40),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2871,(R Z7634 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R Z347 u72 72),(R Z4126 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,(R Z5079 u84 84),Z1402,Z1402⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6470 u24 24),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z719 u80 80),Z4327,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5335 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6692,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3319⟩,⟨⟨(R u4 Z992 4),Z4675,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u103 Z1808 103),Z5659,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,Z7280,Z2651,Z2651⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1317,(R Z4991 u76 76),Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z6280,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2887,Z7700,Z2887,Z2887⟩⟩,⟨⟨Z483,Z4176,Z483,Z483⟩,⟨Z1425,Z5143,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4432,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1583 93),(R Z5368 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z6951 u6 6) u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩,⟨⟨(R u93 Z1082 93),(R Z4907 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z5743,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2742 62),(R Z7372 u40 40),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4066 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z5014 u76 76),Z1348,Z1348⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨(R Z2970 u60 60),Z7762,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z522,Z4228,Z522,Z522⟩,⟨(R u29 Z1474 29),(R Z5203 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),Z6564,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1654,(R Z5414 u84 84),Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R Z7084 u7 7),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z1134,(R Z4926 u76 76),Z1134,Z1134⟩,⟨Z1951,(R Z6036 u6 6),Z1951,Z1951⟩,⟨(R Z2785 u126 126),(R Z7510 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3760⟩⟩,⟨⟨⟨Z291,(R Z4096 u76 76),Z291,Z291⟩,⟨Z1376,(R Z5046 u76 76),Z1376,Z1376⟩,⟨(R u108 Z2217 108),Z6428,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3023 u60 60),Z7845,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4273 u84 84),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u93 Z1495 93),Z5270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6620 u40 40),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u62 Z3278 62)⟩,⟨⟨(R Z932 u84 84),Z4563,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z7180 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3577⟩,⟨⟨(R (R Z1172 u7 7) u24 24),(R (R Z4948 u76 76) u84 84),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1975,(R Z6148 u7 7),Z1975,Z1975⟩,⟨(R u103 Z2829 103),Z7560,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25654 ok25654)
