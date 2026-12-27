import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974965) (lf 1130517865612050452) (lf 57349)) (node (lf 1286173) (lf 810737553593761820) (lf 1044949472289357838) (lf 1286173)) (node (lf 1466523) (lf 711654505716105244) (lf 8781713142954398154832) (lf 1466523)) (node (lf 48934106603545) (lf 7527172397661583638574) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13356032135) (lf 3195149) (lf 1130534359494672422) (lf 13356032135)) (node (lf 25841275035655) (lf 864786790463569966) (lf 7305649325995941199894) (lf 25841275035655)) (node (lf 97926681115941660810297348) (lf 954848891365916700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 864791192469504054) (lf 15101305037) (lf 15101305037))) (node (node (lf 14026924169) (lf 3522869) (lf 138005085749364) (lf 14026924169)) (node (lf 16040452267) (lf 112161125695564) (lf 127557308121120) (lf 16040452267)) (node (lf 44535388921869) (lf 954849990877544478) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564549) (lf 954873079682203720) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879251) (lf 3473755) (lf 9076870015751124008968) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 711652312464211992) (lf 9076626837863919976486) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 8456355880) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 85221278220296) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 1204363) (lf 2072701) (lf 138004279771158) (lf 1204363)) (node (lf 18144022421519) (lf 1008913529384468508) (lf 738671705165398036) (lf 18144022421519)) (node (lf 12953559213) (lf 85769423487004) (lf 9076897092324469669996) (lf 12953559213)) (node (lf 119311441764505) (lf 1135002771931119662) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 900803497552822404) (lf 3162391) (lf 1130534360702631992) (lf 900803497552822404)) (node (lf 31338833174537) (lf 1135006073083625524) (lf 8781541974282720559126) (lf 31338833174537)) (node (lf 963880284776317062) (lf 1008893184392364062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523604047) (lf 954863185017077814) (lf 8523604047) (lf 8523604047))) (node (node (lf 14161207443) (lf 3547567) (lf 630578716770140168) (lf 14161207443)) (node (lf 12282405043) (lf 138551552344142) (lf 7305658340891777351716) (lf 12282405043)) (node (lf 130306155323589) (lf 900815587817930792) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 8265096220299510841420) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026205551489900678) (lf 3408241) (lf 7305649320498383061004) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 783709903281045528) (lf 1044942878038065208) (lf 9076653869361651925142)) (node (lf 121510599237781) (lf 810742496161595436) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211025) (lf 1130533257969762312) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 4630814725) (lf 1040481) (lf 16846225440) (lf 4630814725)) (node (lf 53328528793629) (lf 963857187447791646) (lf 6789149498030877360148) (lf 53328528793629)) (node (lf 8523341879) (lf 7084360458003596869660) (lf 8523341879) (lf 8523341879)) (node (lf 761931) (lf 819754096684089396) (lf 761931) (lf 761931))) (node (node (lf 9887797121270128132100) (lf 3522847) (lf 1130522267014070342) (lf 9887797121270128132100)) (node (lf 59926403915789) (lf 105558351306816) (lf 891802890870751264) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 8264952079822667284510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1013431976714764496) (lf 918839882334961728) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 99516339626131) (lf 3457353) (lf 828737101985218568) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 117656200593475) (lf 7969876235535350530084) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 918834384642424872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638249700) (lf 117655261069390) (lf 15638249700) (lf 15638249700))) (node (node (lf 31337759285257) (lf 3359103) (lf 9076689873965052117004) (lf 31337759285257)) (node (lf 3825639465) (lf 8265006119719660945432) (lf 9076870042139403075640) (lf 3825639465)) (node (lf 48934106488855) (lf 918828890439909420) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1130517865075179532) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 1071946881670430756) (lf 4764803079)) (node (lf 1351843) (lf 10939662376) (lf 8781587009179482718228) (lf 1351843)) (node (lf 106115624304824) (lf 864776898818342940) (lf 106115624304824) (lf 106115624304824)) (node (lf 1728667) (lf 918833288486420532) (lf 1728667) (lf 1728667))) (node (node (lf 43433863536651) (lf 3375405) (lf 1130534362313244752) (lf 43433863536651)) (node (lf 15906349229) (lf 109964249645128) (lf 936849882931986464) (lf 15906349229)) (node (lf 128107668971721) (lf 900806792127774750) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876163) (lf 1135012667536048192) (lf 1876163) (lf 1876163))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 1044936277746974728) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 138549404876924) (lf 8781587017975575740452) (lf 134702591025301)) (node (lf 12396716473473078771784) (lf 954873077803057192) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727060930605) (lf 9298167937122211463254) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119307280490633) (lf 900803493190197272) (lf 7231862345302922264590) (lf 119307280490633)) (node (lf 516147) (lf 1008889885857792024) (lf 8781587036667273412678) (lf 516147)) (node (lf 135804116164807) (lf 7084369475098456277038) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800691) (lf 936833944174329870) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 155659) (lf 974905) (lf 1130533258775068692) (lf 155659)) (node (lf 33537050976269) (lf 864776894858919964) (lf 1071984264193359886) (lf 33537050976269)) (node (lf 2056347) (lf 7526983236581629083676) (lf 1071984269159415896) (lf 2056347)) (node (lf 5973401625) (lf 900815590502498350) (lf 5973401625) (lf 5973401625))) (node (node (lf 40134926082057) (lf 3326221) (lf 891813891691561016) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 963865983540813870) (lf 8707601875600417259542) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 1008892085954936860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 8265042165009354391606) (lf 16980353237) (lf 16980353237))) (node (node (lf 1712269) (lf 3473719) (lf 1130534364192292972) (lf 1712269)) (node (lf 16040452239) (lf 1135019264605519939) (lf 1071975465952673824) (lf 16040452239)) (node (lf 51132727140365) (lf 1008893185466564638) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443580645) (lf 963880278936961096) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615582834823) (lf 3375457) (lf 6789068428839538032652) (lf 100615582834823)) (node (lf 101717107957927) (lf 864774695634141208) (lf 1044949473899970598) (lf 101717107957927)) (node (lf 64327403610181) (lf 117655261069352) (lf 64327403610181) (lf 64327403610181)) (node (lf 61030076637231) (lf 828747552714588168) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 1597587) (lf 1139548161054703836) (lf 90162369658907) (lf 1597587)) (node (lf 86441664369572614550798358) (lf 85770363232284) (lf 891794094777696276) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 123709622493385) (lf 954858786970566702) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 5033287691) (lf 3424537) (lf 1130512371275055172) (lf 5033287691)) (node (lf 10920724715757726105608) (lf 954863182198366262) (lf 9076734915458884042774) (lf 10920724715757726105608)) (node (lf 1646665) (lf 7084324430306089467934) (lf 1646665) (lf 1646665)) (node (lf 15101321375) (lf 1008906379606097974) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801122323) (lf 3260741) (lf 5534689829625983565832) (lf 46732801122323)) (node (lf 16308953267) (lf 963886874261880899) (lf 9076545771971115532324) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 95665028186152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927463) (lf 8265105227498765598796) (lf 16040927463) (lf 16040927463))) (node (node (lf 13745439023113) (lf 3309943) (lf 8707601870102859120652) (lf 13745439023113)) (node (lf 1515577) (lf 9297942723055982067736) (lf 8781541992974418231352) (lf 1515577)) (node (lf 121510330671253) (lf 9297978762848117375020) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 1107970729612066824) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 1024113) (lf 135247849324571) (lf 13221568645)) (node (lf 35736342732825) (lf 86868935335966) (lf 7231952420594004721684) (lf 35736342732825)) (node (lf 12953575607) (lf 8264952078723155656732) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 8265006135112823734324) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13758472331) (lf 3277089) (lf 1130533262130511942) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 1008913531800387648) (lf 1071946878649925664) (lf 90673421238057828838834188)) (node (lf 119311039013063) (lf 7896026205547059920926) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709958062288) (lf 918839885556187200) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 99516339658901) (lf 3457357) (lf 972852292208558088) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 123158389456992) (lf 9002893903664964468772) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 100064014286888) (lf 1712209) (lf 1712209)) (node (lf 15638233288) (lf 123153758814286) (lf 15638233288) (lf 15638233288))) (node (node (lf 48930482233353) (lf 3473791) (lf 9076870017950147264524) (lf 48930482233353)) (node (lf 4362543129) (lf 7822320290746845429784) (lf 9076689904751377694788) (lf 4362543129)) (node (lf 103367511432038939215151174) (lf 963864885774172204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 1130533258238197772) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 1130504672680280102) (lf 2617434119)) (node (lf 29140078370853) (lf 900827139401121836) (lf 9003074038853966594068) (lf 29140078370853)) (node (lf 680003) (lf 8265042150715703230492) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 963869283820683316) (lf 1810525) (lf 1810525))) (node (node (lf 9961593097067773902854) (lf 3506477) (lf 138004280311896) (lf 9961593097067773902854)) (node (lf 1433647) (lf 109964249923656) (lf 1107986671322202144) (lf 1433647)) (node (lf 8560262142083443769540) (lf 900806795349000222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892547) (lf 7822338331533634011208) (lf 1892547) (lf 1892547))) (node (node (lf 30238650343447) (lf 3539285) (lf 8781532959386884407304) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 702645107438092312) (lf 8781623046772594769956) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1135017065582231592) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639757) (lf 1135024762298269782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972861642219094152) (lf 963853888912908312) (lf 1044925283033186318) (lf 972861642219094152)) (node (lf 1007659) (lf 8265096191712208519192) (lf 1062977068696698950) (lf 1007659)) (node (lf 122609976533143) (lf 7896026214343152943150) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 1062934733740933134) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1138821) (lf 7852466233) (lf 1130538756333289492) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 918841536836894748) (lf 9003074035555431710734) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 711654511487467548) (lf 9076861052532334362712) (lf 4362575901)) (node (lf 48933972287513) (lf 7896125293534955274286) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869319544422404) (lf 3260687) (lf 972878684984377400) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 95668451393582) (lf 7674674279463350894614) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 85770363600924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353181) (lf 918834387058524214) (lf 16980353181) (lf 16980353181))) (node (node (lf 1543675923) (lf 3391803) (lf 1108015261108060268) (lf 1543675923)) (node (lf 12953444525) (lf 117653516173347) (lf 134155988795424) (lf 12953444525)) (node (lf 100344237589254090412032012) (lf 1134993975972691998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676933) (lf 9298167929425630068808) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171532435) (lf 3195235) (lf 738667307118886924) (lf 118208171532435)) (node (lf 101717107859607) (lf 1008889885857480728) (lf 1071984265803972646) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 123153758814248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040935654) (lf 1130512367248523272) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 137999849668640) (lf 1409359877)) (node (lf 122606218043535) (lf 864777994370547742) (lf 1107966880112705556) (lf 122606218043535)) (node (lf 16980091037) (lf 7084333436405832597532) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627905638600) (lf 1008901981559586862) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13624270987) (lf 3473693) (lf 138004280148036) (lf 13624270987)) (node (lf 11745468587) (lf 100063074869302) (lf 1071984264730230806) (lf 11745468587)) (node (lf 48933703852103) (lf 9297933719155262193694) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510321753) (lf 100064014762038) (lf 6510321753) (lf 6510321753))) (node (node (lf 46732801187861) (lf 3211591) (lf 1044916486537379848) (lf 46732801187861)) (node (lf 31339638579237) (lf 1135023662652096579) (lf 7969822192339821985828) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 900818886352863272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577847527) (lf 1008918474234003532) (lf 16577847527) (lf 16577847527))) (node (node (lf 31338296188951) (lf 3506553) (lf 8707610877302113878028) (lf 31338296188951)) (node (lf 35737953558553) (lf 7896017195049270280216) (lf 1044953873154506808) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 7896071249239915102252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 137998104789004) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 8389533761) (lf 747687708499165220) (lf 11074183301)) (node (lf 10625612834976808796184) (lf 86869874860062) (lf 8781478922788425629716) (lf 10625612834976808796184)) (node (lf 12819292319) (lf 819740902544556060) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 7527172400960118521908) (lf 2056413) (lf 2056413))) (node (node (lf 11611119757) (lf 3309861) (lf 1107994370387132486) (lf 11611119757)) (node (lf 15906218155) (lf 1135012667535679552) (lf 891803990382395424) (lf 15906218155)) (node (lf 119310502125705) (lf 819742002056183838) (lf 119310502125705) (lf 119310502125705)) (node (lf 827459) (lf 954868681635692608) (lf 827459) (lf 827459))) (node (node (lf 117110136316053) (lf 3440975) (lf 1107960283042938888) (lf 117110136316053)) (node (lf 99517816152213) (lf 123153758814275) (lf 1044943976207532068) (lf 99517816152213)) (node (lf 53331750412361) (lf 954868679756480552) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 963886876006727764) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252200188107210772) (lf 702645109250031640) (lf 738668406630514702) (lf 84628054252200188107210772)) (node (lf 106115288719513) (lf 9298059816646293913624) (lf 8781623064364780814404) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 9298167914032467279916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 698139315632504846) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 1130517866820010022) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 954857684640227372) (lf 891795194289324054) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265060165114212745244) (lf 1728707) (lf 1728707)) (node (lf 6510321693) (lf 1135006070466281524) (lf 6510321693) (lf 6510321693))) (node (node (lf 11745222795) (lf 3506479) (lf 1108004263508508699) (lf 11745222795)) (node (lf 61026049777679) (lf 112155421147171) (lf 936857579513495584) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 9298077834343338311710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 9298077857433082495048) (lf 1925283) (lf 1925283))) (node (node (lf 47832446984211) (lf 3473751) (lf 1044953869933281288) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 702645112269930520) (lf 1099005863434027044) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 963882476215304232) (lf 7718215763) (lf 7718215763)) (node (lf 1135037413930598604) (lf 138546921832560) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269787) (lf 83570400452632) (lf 1044926382544830478) (lf 1269787)) (node (lf 1548459) (lf 963853890657894424) (lf 9003074066341757288518) (lf 1548459)) (node (lf 9076798002144061571222) (lf 819750798149206062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113039213249465437307715638) (lf 85222083526676) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 1130511268676403222) (lf 1138823)) (node (lf 990895282651873428) (lf 954852741669879836) (lf 6051207677487115059220) (lf 990895282651873428)) (node (lf 4094009373) (lf 918820090991149084) (lf 1108016365787070574) (lf 4094009373)) (node (lf 5973286937) (lf 918829989951537198) (lf 5973286937) (lf 5973286937))) (node (node (lf 13490004103) (lf 3522835) (lf 1062950677531951160) (lf 13490004103)) (node (lf 1035927981061849222) (lf 954862087988478004) (lf 1044942875756363798) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 864777994169024542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338079) (lf 1008906378532208694) (lf 6510338079) (lf 6510338079))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 1108016358136594459) (lf 82814444134824463330082835)) (node (lf 12886327468) (lf 10939662414) (lf 1108015258624950304) (lf 12886327468)) (node (lf 114912724082885) (lf 94565516541992) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 1135017065716875336) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 1107962482066194444) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 774702706307989528) (lf 9003074048749571244070) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 6641611587432091074604) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040902830) (lf 1130522262853320712) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 2483134469) (lf 8523849841) (lf 138001863180320) (lf 2483134469)) (node (lf 999903581552459918) (lf 918821190502998046) (lf 7674584206371291693076) (lf 999903581552459918)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905540248) (lf 95665968250926) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 42333143932933) (lf 3408159) (lf 1130534361507938372) (lf 42333143932933)) (node (lf 15772016811) (lf 900825483422752832) (lf 9076861016248450646038) (lf 15772016811)) (node (lf 44535120437257) (lf 783713201815928862) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510223393) (lf 7896107289032050409536) (lf 6510223393) (lf 6510223393))) (node (node (lf 83418980840616371656237060) (lf 3342663) (lf 1044917586049024008) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 117658683834454) (lf 9002839860469435924516) (lf 31339638464533)) (node (lf 52232238784527) (lf 1135006070465789992) (lf 52232238784527) (lf 52232238784527)) (node (lf 16577781927) (lf 112158642667596) (lf 16577781927) (lf 16577781927))) (node (node (lf 48932092846103) (lf 3416479) (lf 8707691942095406694412) (lf 48932092846103)) (node (lf 35737953542185) (lf 8264961083723387158552) (lf 1071984267011932216) (lf 35737953542185)) (node (lf 9003002018649834291348) (lf 900814490990870572) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 1130511268005314572) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 3162371) (lf 972867689868099620) (lf 1105927)) (node (lf 303139) (lf 105564055535656) (lf 9076680871163843870740) (lf 303139)) (node (lf 4362543137) (lf 7822284264148849655836) (lf 4362543137) (lf 4362543137)) (node (lf 2056415) (lf 900818889037381684) (lf 2056415) (lf 2056415))) (node (node (lf 7527046286980775231620) (lf 3227943) (lf 138004280246352) (lf 7527046286980775231620)) (node (lf 12684992677) (lf 107215269642304) (lf 1071947978161569824) (lf 12684992677)) (node (lf 114912455598217) (lf 7822284265248361283614) (lf 114912455598217) (lf 114912455598217)) (node (lf 106994141370981130044981282) (lf 963875881829974080) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 1044926382142177288) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 138551552344176) (lf 9076689887159191650340) (lf 103916265447573)) (node (lf 62128917192781) (lf 1135012667535654952) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1135023662652325972) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 878288798956634136) (lf 1071934784021987342) (lf 101715094462601)) (node (lf 105565532897432) (lf 9298077831044803428376) (lf 9003074065242245660740) (lf 105565532897432)) (node (lf 122610110881943) (lf 1135001672554086444) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513849524) (lf 828747553117241358) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 138004279902246) (lf 11208351879)) (node (lf 1026919682161262724) (lf 107213927350316) (lf 1107967979624333334) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 85769423798300) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389369933) (lf 7527136373262611120182) (lf 8389369933) (lf 8389369933))) (node (node (lf 783713206178758790) (lf 3375413) (lf 130857453862939) (lf 783713206178758790)) (node (lf 11142328850567594852366) (lf 954875276826345507) (lf 1071965570347876384) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 86868935426078) (lf 13758980235) (lf 13758980235)) (node (lf 1876069) (lf 109958679609416) (lf 1876069) (lf 1876069))) (node (node (lf 84023517546404981246148614) (lf 3277145) (lf 1099005861554978824) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 711652309242986520) (lf 9076870031144286797860) (lf 31339772698647)) (node (lf 14295916691) (lf 112158642372648) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 698139315229851656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286299) (lf 89620399243288) (lf 1044942875219492878) (lf 1286299)) (node (lf 1564843) (lf 1008889887871205400) (lf 8781623070961850581072) (lf 1564843)) (node (lf 1777753) (lf 7822284274044454305838) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 1130511268542185492) (lf 135805928128694) (lf 135805928128694)))))) (node (node (node (node (node (lf 90117) (lf 7986913369) (lf 127553751908372) (lf 90117)) (node (lf 18143888187405) (lf 810733699330375708) (lf 8781587005880947834894) (lf 18143888187405)) (node (lf 2056371) (lf 6420178592157042720796) (lf 9003074071839315427408) (lf 2056371)) (node (lf 53332287348761) (lf 900815588220796974) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7305658333200028598407) (lf 3244301) (lf 1130537658029604902) (lf 7305658333200028598407)) (node (lf 56628003282983) (lf 900827139535339566) (lf 7674584207470803320854) (lf 56628003282983)) (node (lf 117111747322053) (lf 963856089681149980) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 7527172402059630149686) (lf 16980386013) (lf 16980386013))) (node (node (lf 1712271) (lf 3359031) (lf 135255500742774) (lf 1712271)) (node (lf 12819226791) (lf 112157702848579) (lf 1071971067906097184) (lf 12819226791)) (node (lf 51132727140421) (lf 963857189192777758) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852564517) (lf 9298113886230101524552) (lf 7852564517) (lf 7852564517))) (node (node (lf 87421443301511) (lf 3490139) (lf 6051171644292049518604) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 783709901133512728) (lf 1044942876830105638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 116555749425192) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826572574767) (lf 738675560167014408) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1335435) (lf 8389566573) (lf 1062934734277804054) (lf 1335435)) (node (lf 34636831121423) (lf 85769423708188) (lf 747678904554356756) (lf 34636831121423)) (node (lf 12953559197) (lf 1134992876326158364) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 95665967972398) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1138699) (lf 3277079) (lf 1130537659237564472) (lf 1138699)) (node (lf 31338833158153) (lf 98964502765620) (lf 9076689879462610255894) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 86868935114782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6375989279) (lf 8265105215404137693238) (lf 6375989279) (lf 6375989279))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 1044912088490803208) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 10939777102) (lf 7674593222366639472676) (lf 12148170899)) (node (lf 114912724033677) (lf 95662746484776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798663) (lf 954875278705459276) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 7674584201973245181964) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7895990173451506008088) (lf 8707746009480191049784) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 810742498443296812) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194641) (lf 1071941932593037320) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 9463472261) (lf 1040449) (lf 129752774836256) (lf 9463472261)) (node (lf 35736342749209) (lf 1008895937332641822) (lf 7969741118750436147220) (lf 35736342749209)) (node (lf 4228243487) (lf 7379508363183486566428) (lf 4228243487) (lf 4228243487)) (node (lf 778323) (lf 7379562419573154644020) (lf 778323) (lf 778323))) (node (node (lf 9887797121271134789636) (lf 3178785) (lf 127556637646918) (lf 9887797121271134789636)) (node (lf 11068316684945203691532) (lf 107215269249088) (lf 936838887815544864) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 810734801861902366) (lf 119310502125765) (lf 119310502125765)) (node (lf 1013431976714764496) (lf 7822338327135587500096) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108525670547) (lf 3375437) (lf 882780298318970888) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 117660831432790) (lf 1044942876695887908) (lf 93091568025198314593337380)) (node (lf 100948774286038799349235726) (lf 963870381587218472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108541542600) (lf 117656200593486) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 48929945329673) (lf 3383707) (lf 1044949472155140108) (lf 48929945329673)) (node (lf 3825639449) (lf 864774698855563288) (lf 1044943978355015748) (lf 3825639449)) (node (lf 65426915254295) (lf 94565516820524) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 127553751842828) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543626759) (lf 3293443) (lf 1071946879522947108) (lf 1543626759)) (node (lf 1368227) (lf 138549404860456) (lf 1044953870738587668) (lf 1368227)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 98963563331636) (lf 2056395) (lf 2056395))) (node (node (lf 25840603750407) (lf 3391789) (lf 1130537660848177232) (lf 25840603750407)) (node (lf 15906218125) (lf 963880277192015939) (lf 972878680487821344) (lf 15906218125)) (node (lf 119311039013001) (lf 8265042151815214858270) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876131) (lf 105561572900928) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 8781478916191355863048) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 138546921832515) (lf 9002947946860493013028) (lf 134702859460757)) (node (lf 12396716473473078755400) (lf 963880277192015912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722466349) (lf 1008923972731666518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119309428007061) (lf 900827138058944536) (lf 7305649321597894688782) (lf 119309428007061)) (node (lf 516139) (lf 83570400542744) (lf 9076734941847163109446) (lf 516139)) (node (lf 118211661586583) (lf 7379517380278345973806) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 1130517865209397262) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 286739) (lf 7986683961) (lf 1071941933398343700) (lf 286739)) (node (lf 85837127537679366701088780) (lf 878307490923020316) (lf 1099005861957632014) (lf 85837127537679366701088780)) (node (lf 9224227824150015983770) (lf 711654508266242076) (lf 1099005866923688024) (lf 9224227824150015983770)) (node (lf 6510288981) (lf 9298059828740921819182) (lf 6510288981) (lf 6510288981))) (node (node (lf 9740061028098481635332) (lf 3162383) (lf 1130512370469748792) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 1008913530592428078) (lf 8781388851895389683734) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 9298167905236374257692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 900819988549009462) (lf 14832803997) (lf 14832803997))) (node (node (lf 1712265) (lf 3506487) (lf 1099008061853302892) (lf 1712265)) (node (lf 131403384971431) (lf 1135019269370642508) (lf 1108004263508508704) (lf 131403384971431)) (node (lf 59928820162573) (lf 1008893186406088734) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241477) (lf 9298122893429356281928) (lf 15638241477) (lf 15638241477))) (node (node (lf 118207768879239) (lf 3408225) (lf 1044916486805815308) (lf 118207768879239)) (node (lf 101717107957911) (lf 900803493189976088) (lf 8781587019075087368230) (lf 101717107957911)) (node (lf 48933972254741) (lf 117656200593448) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438094895) (lf 1130504670667014152) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703804) (lf 90170355646496) (lf 7158066364012550996100)) (node (lf 86441664369572614550798350) (lf 810734798842003486) (lf 972858889278324756) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 8264916049926136627228) (lf 16980091061) (lf 16980091061)) (node (lf 123709622493337) (lf 963865985285799982) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9597722763) (lf 3375389) (lf 1130517868833275972) (lf 9597722763)) (node (lf 3154485291) (lf 963877534855512118) (lf 8781623039076013375510) (lf 3154485291)) (node (lf 44535120453701) (lf 7527046288075924013086) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038111) (lf 9298167919530025418806) (lf 14967038111) (lf 14967038111))) (node (node (lf 29139004497941) (lf 3293509) (lf 666607513789169672) (lf 29139004497941)) (node (lf 16308920467) (lf 1008922877850550356) (lf 7231952429390097743908) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 95665967710248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 963882477960216652) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759301653) (lf 3375481) (lf 8781388846397831544844) (lf 31337759301653)) (node (lf 31339772813353) (lf 783709906502271000) (lf 1044949475107930168) (lf 31339772813353)) (node (lf 134705007206549) (lf 819749698637578284) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679251) (lf 1130538755527983112) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 10000375941) (lf 1024097) (lf 135250333057056) (lf 10000375941)) (node (lf 53328528777241) (lf 107212987826206) (lf 7969822183543728963604) (lf 53328528777241)) (node (lf 12953575599) (lf 810733702350274588) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 864790092018352180) (lf 1827037) (lf 1827037))) (node (node (lf 10537246853) (lf 3195173) (lf 1071965573368102982) (lf 10537246853)) (node (lf 11068532865973856010252) (lf 105564055928896) (lf 1098968476816801824) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 8264961087021922041886) (lf 128107132035271) (lf 128107132035271)) (node (lf 123709823844560) (lf 954868679756595264) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 117108525703317) (lf 3490125) (lf 127552475889672) (lf 117108525703317)) (node (lf 101716973740197) (lf 1135030262339436640) (lf 9076680879959936892964) (lf 101716973740197)) (node (lf 44535523156041) (lf 900825483422728232) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925227) (lf 138546787516494) (lf 1925227) (lf 1925227))) (node (node (lf 48932092911641) (lf 3506559) (lf 6051198666989325418510) (lf 48932092911641)) (node (lf 3825541145) (lf 7896107267041817853976) (lf 1044949475913236548) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 9298122878036193493036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1071941932861472780) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1130511269750145062) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 918828892922937388) (lf 9076861015148939018260) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 900805694897848348) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 1008905280094470196) (lf 6510321749) (lf 6510321749))) (node (node (lf 9961593105863866925062) (lf 3359023) (lf 1062968269717995608) (lf 9961593105863866925062)) (node (lf 25841409253391) (lf 1135017065582231619) (lf 127556502716448) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 918821190637289502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892515) (lf 7896125307828606435400) (lf 1892515) (lf 1892515))) (node (node (lf 47830836387863) (lf 3359063) (lf 1044943974328483848) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 7379400274593406222360) (lf 9076770951952484466724) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 109959619084328) (lf 15101206729) (lf 15101206729)) (node (lf 139104127639725) (lf 1135030259722092640) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972878684850667668) (lf 1008895936929988632) (lf 8781388847497343172622) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 954846691403137048) (lf 1071984267951456326) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 8264961095818015064110) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 1071941932995690510) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1204357) (lf 729145) (lf 85222217744406) (lf 1204357)) (node (lf 103914386137229) (lf 89620667285532) (lf 9076861011850404134926) (lf 103914386137229)) (node (lf 4094074925) (lf 810733698323644444) (lf 1071986469256413292) (lf 4094074925)) (node (lf 5973385241) (lf 8265060175009817395246) (lf 5973385241) (lf 5973385241))) (node (node (lf 9740205152083657170950) (lf 3326223) (lf 1130522266074546232) (lf 9740205152083657170950)) (node (lf 819750800901554310) (lf 95665967882286) (lf 1044936278686498838) (lf 819750800901554310)) (node (lf 1630279) (lf 1134992876461064220) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 9298077847537477845046) (lf 1826911) (lf 1826911))) (node (node (lf 5570207763) (lf 3440955) (lf 1108015258960576620) (lf 5570207763)) (node (lf 1433773) (lf 117653516173379) (lf 135255500439584) (lf 1433773)) (node (lf 100344827885064449117683724) (lf 864785690750451752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676901) (lf 1008916276150272072) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985488007) (lf 3309923) (lf 891789696731185164) (lf 100615985488007)) (node (lf 135802102669479) (lf 83570400231448) (lf 1099005863568244774) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 138546787516456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 936833943771676680) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 8523800687) (lf 101165472088096) (lf 2483101701)) (node (lf 855771350710796430) (lf 878307491057238046) (lf 6125057704176870785044) (lf 855771350710796430)) (node (lf 1564735) (lf 7527055294175667142684) (lf 1564735) (lf 1564735)) (node (lf 8265118743802991411352) (lf 9298167915131978907694) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 1062957274601717828) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 100066497904694) (lf 1108013061749260310) (lf 11611234443)) (node (lf 44535120453641) (lf 774706005782396958) (lf 44535120453641) (lf 44535120453641)) (node (lf 6510288977) (lf 7527172407557188288576) (lf 6510288977) (lf 6510288977))) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 675614713043927048) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 1135023667417153620) (lf 1044936279626022948) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 918833285130780712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911047) (lf 9298167931624653324364) (lf 16040911047) (lf 16040911047))) (node (node (lf 48930482233367) (lf 3187075) (lf 7231952416195958210572) (lf 48930482233367)) (node (lf 4362543159) (lf 8264952076524132401176) (lf 8707836081472738623544) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 864785693971841068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 738675560435449868) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 925793) (lf 828752501791981604) (lf 13221666949)) (node (lf 10625756950164884652056) (lf 95668450738216) (lf 9002839851673342902292) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 7379562406379015110684) (lf 12819226783) (lf 12819226783)) (node (lf 1810587) (lf 900818886755680308) (lf 1810587) (lf 1810587))) (node (node (lf 13758603405) (lf 3326245) (lf 1130538759688732742) (lf 13758603405)) (node (lf 95119232770189) (lf 105561572507683) (lf 936839987327189024) (lf 95119232770189)) (node (lf 128106595147913) (lf 7379562407478526738462) (lf 128106595147913) (lf 128106595147913)) (node (lf 827427) (lf 9298113881832055013440) (lf 827427) (lf 827427))) (node (node (lf 99516339626117) (lf 3457359) (lf 7674584199774221926408) (lf 99516339626117)) (node (lf 134702322573477) (lf 123158389571680) (lf 8707755005684329529380) (lf 134702322573477)) (node (lf 62127843434569) (lf 963875879145439272) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726059) (lf 963886876946251860) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 878287699444989976) (lf 891790796242812942) (lf 84122774184073)) (node (lf 106115288703129) (lf 900803496814116888) (lf 1062977068562481220) (lf 106115288703129)) (node (lf 119311441748167) (lf 1008900882987483180) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 698140415144149006) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 972868789379727398) (lf 11208302727)) (node (lf 810742502000967812) (lf 963864884029186092) (lf 972859988789952534) (lf 810742502000967812)) (node (lf 1613893) (lf 918820093407363100) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 98964503134260) (lf 6241820749) (lf 6241820749))) (node (node (lf 10671480967) (lf 3522863) (lf 1130538760896692312) (lf 10671480967)) (node (lf 11142112669538808283150) (lf 112161125417036) (lf 972886377069330464) (lf 11142112669538808283150)) (node (lf 8560262142083443753096) (lf 918821193858514974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 918844283602698312) (lf 1990851) (lf 1990851))) (node (node (lf 47832447049751) (lf 3490135) (lf 8781623031379431981064) (lf 47832447049751)) (node (lf 1499191) (lf 711652306692849688) (lf 1108013062688784420) (lf 1499191)) (node (lf 5704933395) (lf 1008918473160097832) (lf 5704933395) (lf 5704933395)) (node (lf 1135037413930598572) (lf 129752774959212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 237595) (lf 107212585173016) (lf 8781397854696597929998) (lf 237595)) (node (lf 1548443) (lf 963853891597418520) (lf 9076861042636729712710) (lf 1548443)) (node (lf 9076770979996205891734) (lf 7379562416274619760686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 828747553519894548) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204359) (lf 2072827) (lf 891797948437413910) (lf 1204359)) (node (lf 990895282651873420) (lf 954848888547205148) (lf 6789077440436839301140) (lf 990895282651873420)) (node (lf 8389107757) (lf 85767141785628) (lf 1108019664321953908) (lf 8389107757)) (node (lf 103971162662587912732344344) (lf 963865983540903982) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 10268778629) (lf 3195157) (lf 1130533261190987832) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 954862082686738484) (lf 8781532967083465801750) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 900806791724859422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054863) (lf 100063074959414) (lf 6376054863) (lf 6376054863))) (node (node (lf 10134659219) (lf 3350935) (lf 1108016360619688046) (lf 10134659219)) (node (lf 1466419) (lf 7516831811) (lf 1108016358136594464) (lf 1466419)) (node (lf 130306155323595) (lf 1135001672419213352) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892455) (lf 112157702864972) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 6125057699778824273932) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9297933715856727310360) (lf 9076861025044543668262) (lf 135801968320663)) (node (lf 134704738771155) (lf 783720898397323308) (lf 134704738771155) (lf 134704738771155)) (node (lf 131407344877742) (lf 127553751810056) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630618117) (lf 8523849825) (lf 108862053597216) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 89620801503262) (lf 7969732111551181389844) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 783712104586002460) (lf 8523358271) (lf 8523358271)) (node (lf 1008925627771322520) (lf 1135002772065714222) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42334217805837) (lf 3440927) (lf 1130537660042870852) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 747687700647411744) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 783713204097630238) (lf 48933166948361) (lf 48933166948361)) (node (lf 106389051217826615441096736) (lf 900825486107148352) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 86321931657363) (lf 3375433) (lf 8781325793804024987656) (lf 86321931657363)) (node (lf 64325255864357) (lf 117655261069379) (lf 9076626836764408348708) (lf 64325255864357)) (node (lf 61028331806735) (lf 98964502642728) (lf 61028331806735) (lf 61028331806735)) (node (lf 15503777959) (lf 1135019264740130892) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143619751945) (lf 3441021) (lf 8781478918390379118604) (lf 18143619751945)) (node (lf 35737953542169) (lf 819738702581776408) (lf 1099005864776204344) (lf 35737953542169)) (node (lf 1761367) (lf 900814491930394668) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 891797947766325260) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 127554355945508) (lf 1006706695)) (node (lf 319523) (lf 112155286634531) (lf 1044943975133790228) (lf 319523)) (node (lf 11806208975238779568160) (lf 7896071240443822080028) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1826971) (lf 9298059832039456702516) (lf 1826971) (lf 1826971))) (node (node (lf 1171471) (lf 3309863) (lf 1062963871671484496) (lf 1171471)) (node (lf 11611185293) (lf 918844280247222339) (lf 1107976775717404704) (lf 11611185293)) (node (lf 128107668906181) (lf 7896071241543333707806) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892581) (lf 1008911877164236864) (lf 1892581) (lf 1892581))) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7231952413996934955016) (lf 7822122132367603810436)) (node (lf 134702859493557) (lf 10939777136) (lf 7969930278730879074340) (lf 134702859493557)) (node (lf 62128917192777) (lf 105561572507688) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930667) (lf 116556689178708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 119307280507017) (lf 810731500307120152) (lf 1107963581577822222) (lf 119307280507017)) (node (lf 105565532881048) (lf 918817895323631640) (lf 9076861041537218084932) (lf 105565532881048)) (node (lf 135804250415303) (lf 8264952088618760306734) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 1130511268139532302) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1062940781927301158) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 6125057705276382412822) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7896161312436369653788) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241755165) (lf 7822284278442500816950) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722761) (lf 3391797) (lf 130857454231662) (lf 9597722761)) (node (lf 11142328850567594819598) (lf 954875276826345539) (lf 1098987168514752544) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 86869874950174) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852630117) (lf 1135017065582280776) (lf 7852630117) (lf 7852630117))) (node (node (lf 84023517546408279848181766) (lf 3359067) (lf 1108013060809736200) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 7895918115857467949080) (lf 7674674288259443916838) (lf 65424767508519)) (node (lf 16309215443) (lf 117653516173352) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413527748780) (lf 1130484879457419272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1302683) (lf 83571339976728) (lf 8781532962685419290638) (lf 1302683)) (node (lf 1564827) (lf 1134990677303492632) (lf 1062977069367787600) (lf 1564827)) (node (lf 53332287348821) (lf 7896071250339426730030) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 891797948303196180) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 155653) (lf 7986913337) (lf 138004279754772) (lf 155653)) (node (lf 51129505521685) (lf 819740898585133084) (lf 8781623034677966864398) (lf 51129505521685)) (node (lf 1400987) (lf 7084261378811794538524) (lf 9076861048134287851600) (lf 1400987)) (node (lf 5973401673) (lf 7896107279136445759534) (lf 5973401673) (lf 5973401673))) (node (node (lf 1122313) (lf 3260685) (lf 1107976778201088038) (lf 1122313)) (node (lf 30239724199943) (lf 95668451000366) (lf 7969732112650693017622) (lf 30239724199943)) (node (lf 117111747289221) (lf 9298122869240100470812) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101304989) (lf 900819986267308086) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155209) (lf 3408183) (lf 138005219967094) (lf 1155209)) (node (lf 11745419407) (lf 112163273179212) (lf 1107999865461932064) (lf 11745419407)) (node (lf 59928820162629) (lf 9298122870339612098590) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 954873080621727816) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985504407) (lf 3539291) (lf 1044913188270882828) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 810731499300388888) (lf 8707745999584586399782) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 1135023662652096552) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856700463) (lf 747682759421771784) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1597579) (lf 114852565098911132447113276) (lf 1071941933532561430) (lf 1597579)) (node (lf 34636696838159) (lf 107212853608476) (lf 828743699054985236) (lf 34636696838159)) (node (lf 16980123837) (lf 85770363011100) (lf 16980123837) (lf 16980123837)) (node (lf 123709622509721) (lf 954858786031042606) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1006739467) (lf 3375385) (lf 1130538758749208632) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 864791188510081078) (lf 1044949472826228758) (lf 10920724715757726105608)) (node (lf 8486466154191170060422) (lf 86869874638878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523603999) (lf 963870383332311094) (lf 8523603999) (lf 8523603999))) (node (node (lf 1220629) (lf 3195205) (lf 1044913188002447368) (lf 1220629)) (node (lf 16308936883) (lf 8456355907) (lf 7969741127546529169444) (lf 16308936883)) (node (lf 130306155323533) (lf 963865983540641832) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798631) (lf 9298113888429124780108) (lf 7986798631) (lf 7986798631))) (node (node (lf 1253401) (lf 3482023) (lf 7969732107153134878732) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8264925054926368129048) (lf 8781532985775163473976) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 7896026213243641315372) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171728) (lf 1130534357481406472) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 10000343173) (lf 8523751521) (lf 130852286480416) (lf 10000343173)) (node (lf 53328528793625) (lf 1008913529518686238) (lf 1044926382947483668) (lf 53328528793625)) (node (lf 8523341871) (lf 810733700068573212) (lf 8523341871) (lf 8523341871)) (node (lf 680011) (lf 7527136372163099492404) (lf 680011) (lf 680011))) (node (node (lf 10537246859) (lf 3211553) (lf 138004280164422) (lf 10537246859)) (node (lf 11068532865973856059428) (lf 954868679756505152) (lf 972867685371379744) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 7084369466302363254814) (lf 128106595147973) (lf 128106595147973)) (node (lf 123709958095064) (lf 7896125303430559924288) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117110136283283) (lf 3391821) (lf 891787497707929608) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 123156241973344) (lf 8707745998485074772004) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 1008906378532012072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541542600) (lf 123152819290190) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 48932092846101) (lf 3408255) (lf 1062977064804384780) (lf 48932092846101)) (node (lf 35737953443865) (lf 864774699795087384) (lf 8781541999571487998020) (lf 35737953443865)) (node (lf 65426781003799) (lf 954857686519414828) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 138004279689228) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617368583) (lf 3326211) (lf 1107975678689460260) (lf 2617368583)) (node (lf 1400995) (lf 10939777064) (lf 8781623037976501747732) (lf 1400995)) (node (lf 581699) (lf 900805692616146972) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 98964502855732) (lf 1663131) (lf 1663131))) (node (node (lf 43433863667727) (lf 3440941) (lf 1130538760359821392) (lf 43433863667727)) (node (lf 130303739076749) (lf 963880284506996808) (lf 127555697311776) (lf 130303739076749)) (node (lf 128107132035209) (lf 900806794409476126) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925351) (lf 1135012667670364224) (lf 1925351) (lf 1925351))) (node (node (lf 1237015) (lf 3473749) (lf 9002839845076273135624) (lf 1237015)) (node (lf 134702322458773) (lf 138551552360572) (lf 9076734923155465437220) (lf 134702322458773)) (node (lf 123709085556937) (lf 1008916274136809512) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 1135024762163953750) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007049) (lf 918817891968114712) (lf 7674584203072756809742) (lf 119309428007049)) (node (lf 1007679) (lf 83571340066840) (lf 1044953874094030918) (lf 1007679)) (node (lf 135804116164759) (lf 7527091332868290822190) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800663) (lf 127553751859214) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958553) (lf 1130534358286712852) (lf 77978150488493595035746308)) (node (lf 85837127663781805736280084) (lf 900805692213452828) (lf 1108013061212389390) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 8264852999531353325596) (lf 1108013066178445400) (lf 1548349)) (node (lf 53332287332377) (lf 900815591442022446) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9740205143286557491204) (lf 3211535) (lf 936849887965347896) (lf 9740205143286557491204)) (node (lf 88859811120682653817520134) (lf 95668451278894) (lf 9002749780780306956310) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1008892086894460956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 900819989488533558) (lf 16980353229) (lf 16980353229))) (node (node (lf 114358739894408) (lf 3522871) (lf 1130537662727225452) (lf 114358739894408)) (node (lf 131403384938639) (lf 112158642372675) (lf 129757942218784) (lf 131403384938639)) (node (lf 59928551661581) (lf 1134993975838375966) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241445) (lf 963880279876485192) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782161559) (lf 3514795) (lf 9076464693983683182604) (lf 118209782161559)) (node (lf 105015777091751) (lf 83568118530072) (lf 1044953871946547238) (lf 105015777091751)) (node (lf 64327403610133) (lf 123152819290152) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361578709332567834670) (lf 882790748243132424) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1089541) (lf 1139548161054572732) (lf 90168208162848) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 819741998096760862) (lf 127553281196052) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 774704905331245084) (lf 12684992669) (lf 12684992669)) (node (lf 119311307448473) (lf 9298122879135705120814) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11476770955) (lf 3391773) (lf 1130522266879852612) (lf 11476770955)) (node (lf 3154468875) (lf 1008913531129298998) (lf 9076770944255903072278) (lf 3154468875)) (node (lf 48933166964805) (lf 774706002561171486) (lf 48933166964805) (lf 48933166964805)) (node (lf 1843297) (lf 1008906380545622070) (lf 1843297) (lf 1843297))) (node (node (lf 46731190542357) (lf 3342661) (lf 6789068426640514777096) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 116555749425219) (lf 7305739405685070168100) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 819754091852234792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257863) (lf 9298122895628379537484) (lf 15638257863) (lf 15638257863))) (node (node (lf 48929945346069) (lf 3424633) (lf 9076536751577721241612) (lf 48929945346069)) (node (lf 31339772813337) (lf 7084360455804573614104) (lf 8707800052675719594040) (lf 31339772813337)) (node (lf 134704470204565) (lf 7527136367765052981292) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 1130484879725854732) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074117765) (lf 1024065) (lf 135248185573408) (lf 11074117765)) (node (lf 53330676293661) (lf 1134993975838007326) (lf 1044936278552281108) (lf 53330676293661)) (node (lf 12953575583) (lf 7896026204447548293148) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 9298023803242437673012) (lf 1810643) (lf 1810643))) (node (node (lf 11610988677) (lf 3227941) (lf 1130534361642156102) (lf 11610988677)) (node (lf 11611234469) (lf 105560633008192) (lf 1107975676205760544) (lf 11611234469)) (node (lf 114912455614601) (lf 819742001116659742) (lf 114912455614601) (lf 114912455614601)) (node (lf 843877) (lf 105560633098304) (lf 843877) (lf 843877))) (node (node (lf 99516071190661) (lf 3359055) (lf 1062924286098145288) (lf 99516071190661)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 7674737337554715590692) (lf 101716973740181)) (node (lf 53331750412365) (lf 918839882200645672) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 8456634446) (lf 7449976939) (lf 7449976939))) (node (node (lf 48932092846089) (lf 3539327) (lf 1044916486940033038) (lf 48932092846089)) (node (lf 106115288719541) (lf 8265042148516679974936) (lf 8781587035567761784900) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 963864886713696300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1130534357749841932) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1130512369261789222) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 738672804677025814) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 900805695837372444) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 9298167918430513791028) (lf 6510321741) (lf 6510321741))) (node (node (lf 9961593105864873598982) (lf 3408175) (lf 1130534362850115672) (lf 9961593105864873598982)) (node (lf 34637770711055) (lf 109959619084355) (lf 1071964470836232224) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 8265060166213724373022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 8265060189303468556360) (lf 1990891) (lf 1990891))) (node (node (lf 47832447000599) (lf 3408215) (lf 1044949471886704648) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 702645109988229144) (lf 1062977066414997540) (lf 9002839869819446395028)) (node (lf 1728595) (lf 112155421147176) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 123153758945376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878684850667656) (lf 1008913529116033048) (lf 9002749776382260445198) (lf 972878684850667656)) (node (lf 1564861) (lf 954846692342661144) (lf 1108013064970485830) (lf 1564861)) (node (lf 9076798002144061571270) (lf 819750797209681966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65428660084791) (lf 1130534357884059662) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1335429) (lf 1693418338862694456) (lf 747682760361295894) (lf 1335429)) (node (lf 846763051944411276) (lf 85767142006812) (lf 9076870019049658892302) (lf 846763051944411276)) (node (lf 4094074909) (lf 864776894657396764) (lf 1099008067020685420) (lf 4094074909)) (node (lf 6510288969) (lf 918829989012013102) (lf 6510288969) (lf 6510288969))) (node (node (lf 9740205152083657170948) (lf 3424531) (lf 127555698122808) (lf 9740205152083657170948)) (node (lf 1035927981531652258) (lf 864790088998453300) (lf 8781478923887937257494) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 783713199668396062) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338135) (lf 918834387998048310) (lf 6510338135) (lf 6510338135))) (node (node (lf 3422740499) (lf 3473723) (lf 1130538762238869612) (lf 3422740499)) (node (lf 1581231) (lf 123158389325902) (lf 1071986461069115424) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 900814488306286632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 1135017065582559304) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171532423) (lf 3244397) (lf 127552744325132) (lf 118208171532423)) (node (lf 135802102669463) (lf 83571339755544) (lf 1108013062823002150) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 8456634408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1130517864806744072) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 107756703186971) (lf 4630585349)) (node (lf 999886538786652302) (lf 900806791725080606) (lf 7231862348601457147924) (lf 999886538786652302)) (node (lf 4362592311) (lf 783712102304301084) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905638552) (lf 1008901982499110958) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1155085) (lf 3522845) (lf 1130533261996294212) (lf 1155085)) (node (lf 15772000427) (lf 100064014393398) (lf 8781713111068560949270) (lf 15772000427)) (node (lf 48933166964745) (lf 7084333437505344225310) (lf 48933166964745) (lf 48933166964745)) (node (lf 53332287299617) (lf 900825483825446976) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 83418980840616371656237074) (lf 3260743) (lf 6789077433839769534472) (lf 83418980840616371656237074)) (node (lf 64324987412517) (lf 116556688949315) (lf 8707691955289546227748) (lf 64324987412517)) (node (lf 61028331806791) (lf 954862082686615592) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911015) (lf 1008918475173527628) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301641) (lf 3219847) (lf 7674674273965792755724) (lf 31337759301641)) (node (lf 3825655849) (lf 810731503327019032) (lf 8781623057767711047736) (lf 3825655849)) (node (lf 9002984002601856041108) (lf 864785694911365164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 828747552983023628) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 925761) (lf 936838892849070116) (lf 13221798021)) (node (lf 10625756967207516225560) (lf 107214061027368) (lf 1044942875622146068) (lf 10625756967207516225560)) (node (lf 864796144030826654) (lf 7527136358968959959068) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827027) (lf 7822320306140008218676) (lf 1827027) (lf 1827027))) (node (node (lf 13758734477) (lf 3162407) (lf 1130522267685158992) (lf 13758734477)) (node (lf 130303739125925) (lf 105564056043584) (lf 972868784883023904) (lf 130303739125925)) (node (lf 119311039013061) (lf 7527136360068471586846) (lf 119311039013061) (lf 119311039013061)) (node (lf 843843) (lf 954868682575216704) (lf 843843) (lf 843843))) (node (node (lf 117108525670533) (lf 3539279) (lf 1044925282630533128) (lf 117108525670533)) (node (lf 134702322573461) (lf 138549404860528) (lf 8781541981979301953572) (lf 134702322573461)) (node (lf 53331750395977) (lf 1008911876090232872) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943819) (lf 1008922872280514644) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 734173610880778264) (lf 972855590743441422) (lf 101715094462613)) (node (lf 105565532897460) (lf 8265060162915189489688) (lf 1071984267817238596) (lf 105565532897460)) (node (lf 119311441748119) (lf 1135001672419770412) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 85221680873486) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 1130522264866586662) (lf 13355786375)) (node (lf 1026919682631049378) (lf 1008913530458210348) (lf 127553415413782) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 9298077833243826683932) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1135006070600597556) (lf 8389369941) (lf 8389369941))) (node (node (lf 11745222791) (lf 3309875) (lf 129757942603884) (lf 11745222791)) (node (lf 11142328850567594852390) (lf 112155421147203) (lf 127556636950560) (lf 11142328850567594852390)) (node (lf 5302231115) (lf 963857187447881758) (lf 5302231115) (lf 5302231115)) (node (lf 1990819) (lf 963880277192065096) (lf 1990819) (lf 1990819))) (node (node (lf 84022336846697872777953286) (lf 3539287) (lf 1062977064535949320) (lf 84022336846697872777953286)) (node (lf 31339772796967) (lf 6715326495137909162008) (lf 8781713118765142343716) (lf 31339772796967)) (node (lf 14430150867) (lf 112157702848552) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 698134917183275016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253979) (lf 1134996726496591896) (lf 1044936278149627918) (lf 253979)) (node (lf 2056381) (lf 1008889886931681304) (lf 9076870049835984470086) (lf 2056381)) (node (lf 9076798002144061472918) (lf 7527136368864564609070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 1130504671472320532) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1335431) (lf 2056435) (lf 1130517865746268182) (lf 1335431)) (node (lf 8117414155484147122316) (lf 963856087936163868) (lf 7969669061156398088212) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 954848888546983964) (lf 9003083094431732973676) (lf 8389107741)) (node (lf 123709622509781) (lf 1008901980485697582) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13490004101) (lf 3227925) (lf 1071957873766367259) (lf 13490004101)) (node (lf 31338833174565) (lf 1008913530995081268) (lf 9002893895968383074326) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 918821190502776862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523604055) (lf 100064014483510) (lf 8523604055) (lf 8523604055))) (node (node (lf 12013707411) (lf 3375425) (lf 1130538762373087342) (lf 12013707411)) (node (lf 3691421747) (lf 13087146062) (lf 1108019656671526944) (lf 3691421747)) (node (lf 130305886871749) (lf 94566456066088) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986864231) (lf 1135019264605536332) (lf 7986864231) (lf 7986864231))) (node (node (lf 7896026205551489900690) (lf 3309935) (lf 6789140486433576091660) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 774702707247513624) (lf 9076870032243798425638) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 783720900679024684) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211053) (lf 138004279656456) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 2483200005) (lf 8523849793) (lf 114359611818016) (lf 2483200005)) (node (lf 18144022470681) (lf 86866653634590) (lf 1044925283435839508) (lf 18144022470681)) (node (lf 4228309039) (lf 9297942725255005323292) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 8264961099116549947444) (lf 778333) (lf 778333))) (node (node (lf 9887652997285959254020) (lf 3473695) (lf 1107993270875504708) (lf 9887652997285959254020)) (node (lf 1417261) (lf 918839882200670272) (lf 828752495148040224) (lf 1417261)) (node (lf 48933703852041) (lf 783713205037154334) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025179345) (lf 9298059838636526469184) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 99516071190675) (lf 3408201) (lf 738665108095631368) (lf 99516071190675)) (node (lf 64325255864341) (lf 1135024762163740739) (lf 7305793448880598712356) (lf 64325255864341)) (node (lf 61028197556239) (lf 864791188308672552) (lf 61028197556239) (lf 61028197556239)) (node (lf 9076870068535266164902) (lf 116555749425230) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31338296188949) (lf 3473789) (lf 1044942875085275148) (lf 31338296188949)) (node (lf 4362543157) (lf 819738703521300504) (lf 1108013064030961720) (lf 4362543157)) (node (lf 48934106587207) (lf 8265060173910305767468) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679253) (lf 1130512367516958732) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543577607) (lf 3195139) (lf 1062939682415673380) (lf 1543577607)) (node (lf 352291) (lf 112163272884264) (lf 8781541973183208931348) (lf 352291)) (node (lf 12953575609) (lf 864776897878818844) (lf 12953575609) (lf 12953575609)) (node (lf 1728715) (lf 900818889976905780) (lf 1728715) (lf 1728715))) (node (node (lf 25840603750411) (lf 3326247) (lf 1130533262801600592) (lf 25840603750411)) (node (lf 15906218149) (lf 109956397858851) (lf 882806686598234144) (lf 15906218149)) (node (lf 119310502109321) (lf 864777997390446622) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925349) (lf 9298167925027583557696) (lf 1925349) (lf 1925349))) (node (node (lf 7822230220957885309074) (lf 3342673) (lf 7674674271766769500168) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 8456634435) (lf 1044949473765752868) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 918844280247222312) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129722662989) (lf 1135023662786642004) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 119309428007063) (lf 864780748853870616) (lf 6125057700878335901710) (lf 119309428007063)) (node (lf 499755) (lf 954846689524039704) (lf 9076870048736472842308) (lf 499755)) (node (lf 119311441649815) (lf 810743597954924590) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 891797947900542990) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 1130533259983028262) (lf 11208417415)) (node (lf 1368103) (lf 1135014320024813612) (lf 6789140491931134230550) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 954848890426392604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369885) (lf 7896071254737473241142) (lf 8389369885) (lf 8389369885))) (node (node (lf 1171597) (lf 3424565) (lf 138004683096174) (lf 1171597)) (node (lf 11745452199) (lf 963882476215304259) (lf 1107994367903711264) (lf 11745452199)) (node (lf 1679437) (lf 7896161313535881281566) (lf 1679437) (lf 1679437)) (node (lf 7315693637) (lf 109959619133512) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301523) (lf 3391835) (lf 9003074032256896827400) (lf 87421443301523)) (node (lf 65424633159703) (lf 8264852997332330070040) (lf 1044936279760240678) (lf 65424633159703)) (node (lf 14430134419) (lf 123151745400872) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 698140414741495816) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 711654507528044572) (lf 1044943974731137038) (lf 1269907)) (node (lf 2056383) (lf 83571340345368) (lf 1071984268622544976) (lf 2056383)) (node (lf 48934106603593) (lf 864786793483468846) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 1130512368053829652) (lf 135805122822326) (lf 135805122822326)))))) (node (node (node (node (node (lf 90119) (lf 974937) (lf 1062934734143586324) (lf 90119)) (node (lf 51129505521677) (lf 864780749122306076) (lf 1062977064938602510) (lf 51129505521677)) (node (lf 2056363) (lf 7379409283991684235292) (lf 1062977069904658520) (lf 2056363)) (node (lf 48934106505241) (lf 8265042160611307880494) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 22541666164741) (lf 3293453) (lf 1130538757541249062) (lf 22541666164741)) (node (lf 56628540203047) (lf 107214061289518) (lf 1044925283570057238) (lf 56628540203047)) (node (lf 125908377182341) (lf 963856090620674076) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832804045) (lf 7896107283534492270646) (lf 14832804045) (lf 14832804045))) (node (node (lf 14026907785) (lf 3424567) (lf 1071986464089030764) (lf 14026907785)) (node (lf 16040452263) (lf 1135019267223158860) (lf 127557845057568) (lf 16040452263)) (node (lf 44535388872717) (lf 963857190132301854) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 8265105225299742343240) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171548823) (lf 3318163) (lf 8707502790911056789516) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 819738698689347608) (lf 8781532975879558823974) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 1008923970718318632) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438324303) (lf 1130494775062216712) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1335443) (lf 139104664527037) (lf 1130538756467507222) (lf 1335443)) (node (lf 86440483642843358226989070) (lf 1134992876326379548) (lf 882786895388737556) (lf 86440483642843358226989070)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 119311441666201) (lf 9298113871936450363438) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 2885804043) (lf 3408153) (lf 891820488761327684) (lf 2885804043)) (node (lf 1333096278779019300) (lf 900819985864613942) (lf 8781587010278994346006) (lf 1333096278779019300)) (node (lf 1035945575395639430) (lf 6641602572536254922782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321431) (lf 963870384271835190) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190509587) (lf 3227973) (lf 8781289765007005958152) (lf 46731190509587)) (node (lf 12282388627) (lf 13087260750) (lf 1044926384021225508) (lf 12282388627)) (node (lf 130305886822541) (lf 1008901980485435432) (lf 130305886822541) (lf 130305886822541)) (node (lf 6912794663) (lf 954875279644983372) (lf 6912794663) (lf 6912794663))) (node (node (lf 18143619768341) (lf 3252619) (lf 1044925282898968588) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 783709905562746904) (lf 7674737348549831868472) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 819749697698054188) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1098963530357309448) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074084997) (lf 8523751489) (lf 138004682096672) (lf 11074084997)) (node (lf 53330676293663) (lf 89620801781790) (lf 9076545763175022510100) (lf 53330676293663)) (node (lf 8523341855) (lf 7896017197248293535772) (lf 8523341855) (lf 8523341855)) (node (lf 1007699) (lf 7822284277342989189172) (lf 1007699) (lf 1007699))) (node (node (lf 11610988683) (lf 3244321) (lf 1062958374113345606) (lf 11610988683)) (node (lf 11068532865973856059404) (lf 963875879145463872) (lf 127554354970656) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 7379517371482252951582) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709958095056) (lf 918839884616663104) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657349) (lf 3440973) (lf 936823494652723208) (lf 86321931657349)) (node (lf 93091568007182266614972436) (lf 123152819290179) (lf 8781532974780047196196) (lf 93091568007182266614972436)) (node (lf 100949364644900102929432590) (lf 100063074762792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638249672) (lf 1135030259721961550) (lf 15638249672) (lf 15638249672))) (node (node (lf 31338296188937) (lf 3441023) (lf 9076861010750892507148) (lf 31338296188937)) (node (lf 4362543145) (lf 900803493592891416) (lf 9002902928456405270596) (lf 4362543145)) (node (lf 65426780905495) (lf 9298113870836938735660) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 1062934733606715404) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 828753601303609382) (lf 4764852231)) (node (lf 1466531) (lf 900814488306475052) (lf 1071984264596013076) (lf 1466531)) (node (lf 614467) (lf 7822320292945868685340) (lf 614467) (lf 614467)) (node (lf 9224371956932425629850) (lf 7896161325630509187124) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9961448981879698046982) (lf 3457325) (lf 127557845606488) (lf 9961448981879698046982)) (node (lf 8707709974640019669132) (lf 1008916280780783688) (lf 1071957873766367264) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 9298059819944828796958) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990887) (lf 918844280381472840) (lf 1990887) (lf 1990887))) (node (node (lf 17044108140563) (lf 3490133) (lf 1044942874816839688) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 5829873772398985314328) (lf 1044953871812329508) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 109958679560232) (lf 14027432137) (lf 14027432137)) (node (lf 110016382146554406048989228) (lf 117656200806486) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 828746454143238280) (lf 954846689523949592) (lf 7969732108252646506510) (lf 828746454143238280)) (node (lf 417835) (lf 7896161310237346398232) (lf 9076770970644182138950) (lf 417835)) (node (lf 135804653068487) (lf 819750794927980590) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 138004279705614) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1106053) (lf 958521) (lf 1130537656821645332) (lf 1106053)) (node (lf 85837127663781805736280076) (lf 918820090991370268) (lf 8781713106670514438158) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 711654510547943452) (lf 9003074076237361938520) (lf 4362575917)) (node (lf 5973385289) (lf 918829986730311726) (lf 5973385289) (lf 5973385289))) (node (node (lf 9740205152082650513412) (lf 3244303) (lf 1130517868027969592) (lf 9740205152082650513412)) (node (lf 88859811120685952352403462) (lf 107214061568046) (lf 7231952421693516349462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1134992876326748188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 8265060179407863906358) (lf 14832738461) (lf 14832738461))) (node (node (lf 1204243) (lf 3359035) (lf 1108015258624950299) (lf 1204243)) (node (lf 8781505959233624260750) (lf 112163273293900) (lf 130857453862944) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 86869875228702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443613413) (lf 1008916275210747976) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985488019) (lf 3162467) (lf 6051207673089068548108) (lf 100615985488019)) (node (lf 105015777091735) (lf 963853888912687128) (lf 1062977066549215270) (lf 105015777091735)) (node (lf 64327135043605) (lf 1135030259721961512) (lf 64327135043605) (lf 64327135043605)) (node (lf 110620845065368920025317422) (lf 891797947497889800) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 872488965) (lf 1139548160517701820) (lf 91269867290656) (lf 872488965)) (node (lf 105014031999119) (lf 864780749256523806) (lf 1071938082556870676) (lf 105014031999119)) (node (lf 16980091053) (lf 774704906270769180) (lf 16980091053) (lf 16980091053)) (node (lf 123709622395033) (lf 963865986225324078) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11476787339) (lf 3440925) (lf 127556503429188) (lf 11476787339)) (node (lf 7181033515) (lf 100066497790006) (lf 1062977065475473430) (lf 7181033515)) (node (lf 40136939708425) (lf 774706004842872862) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332689952801) (lf 1135007169977909302) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46732801155093) (lf 3162439) (lf 7969660047360073564168) (lf 46732801155093)) (node (lf 1482805) (lf 1135023665269669972) (lf 7674674287159932289060) (lf 1482805)) (node (lf 8707854109071898132620) (lf 864790088797028392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257831) (lf 963882478899740748) (lf 15638257831) (lf 15638257831))) (node (node (lf 18143619768329) (lf 3449251) (lf 1044926382410612748) (lf 18143619768329)) (node (lf 3825655861) (lf 7379508360984463310872) (lf 8781587028970692018232) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 864785691690139692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 85221546655756) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 8389533793) (lf 138005219033120) (lf 13221601413)) (node (lf 53330676293657) (lf 89620801896478) (lf 8707691946493453205524) (lf 53330676293657)) (node (lf 12819292335) (lf 819740901605031964) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 864790092957876276) (lf 1810635) (lf 1810635))) (node (node (lf 13758472325) (lf 3260709) (lf 1130537660177088582) (lf 13758472325)) (node (lf 11611234445) (lf 107215269527616) (lf 828753594659684384) (lf 11611234445)) (node (lf 128107668906183) (lf 9297978755151535980574) (lf 128107668906183) (lf 128107668906183)) (node (lf 942181) (lf 105561572622400) (lf 942181) (lf 942181))) (node (node (lf 117108257235077) (lf 3408207) (lf 1071931485487104008) (lf 117108257235077)) (node (lf 134702591025331) (lf 123156242088032) (lf 7969885242734605287460) (lf 134702591025331)) (node (lf 62127843434573) (lf 105558351282216) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 138546921832526) (lf 16040960235) (lf 16040960235))) (node (node (lf 84626873552489231146975240) (lf 734172511369134104) (lf 6051207674188580175886) (lf 84626873552489231146975240)) (node (lf 101717107974297) (lf 900803495874592792) (lf 1044953873959813188) (lf 101717107974297)) (node (lf 103367511432038939215052822) (lf 1008900882047959084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1130537656284774412) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 936839992360697894) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 94568939372588) (lf 828744798566613014) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 918820091125661724) (lf 1663171) (lf 1663171)) (node (lf 8389402717) (lf 1008905281033994292) (lf 8389402717) (lf 8389402717))) (node (node (lf 10671480971) (lf 3457327) (lf 1130537661385048152) (lf 10671480971)) (node (lf 61027123585063) (lf 109964250038344) (lf 1107993268392067104) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 918821192918990878) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 918844282663174216) (lf 1925315) (lf 1925315))) (node (node (lf 47830836371475) (lf 3424599) (lf 8781587002582412951560) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 1071984265669754916) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 954875276826345512) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1135030259856408672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 972878684850651272) (lf 89620399128600) (lf 9076536752677232869390) (lf 972878684850651272)) (node (lf 1548467) (lf 8265105198911463276568) (lf 8781713137456840015942) (lf 1548467)) (node (lf 8191327264458147414166) (lf 9297978763947629002798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 698140415546802196) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 828747553654112278) (lf 1597573)) (node (lf 990878240020267148) (lf 107212853329948) (lf 675621310113693716) (lf 990878240020267148)) (node (lf 8389107765) (lf 900805692213231644) (lf 1108015266275442796) (lf 8389107765)) (node (lf 6510288921) (lf 9298077843139431333934) (lf 6510288921) (lf 6510288921))) (node (node (lf 10268778631) (lf 3490067) (lf 138004280049720) (lf 10268778631)) (node (lf 1035923583015338118) (lf 900818886352986164) (lf 9076626829067826954262) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 819741997224230942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523620447) (lf 963870381587415094) (lf 8523620447) (lf 8523620447))) (node (node (lf 5570224147) (lf 3506491) (lf 1130537662861443182) (lf 5570224147)) (node (lf 1581229) (lf 7516831779) (lf 1099008059235991584) (lf 1581229)) (node (lf 100344827939109294114897932) (lf 918828887084204072) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 109959619412040) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782210711) (lf 3309933) (lf 1071933684510359564) (lf 118209782210711)) (node (lf 100617327796375) (lf 8264916047727113371672) (lf 8781713119864653971494) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 138546921832488) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040935598) (lf 972862740790706184) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 1409392645) (lf 1040509) (lf 107762541953056) (lf 1409392645)) (node (lf 999903581552459926) (lf 900827138461597726) (lf 7305649324896429572116) (lf 999903581552459926)) (node (lf 4362592303) (lf 7822203199355556839452) (lf 4362592303) (lf 4362592303)) (node (lf 977398781112287384) (lf 1135002771931398190) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 42333143932939) (lf 3359007) (lf 1071964473856475204) (lf 42333143932939)) (node (lf 11745452171) (lf 107214598553654) (lf 9003074039953478221846) (lf 11745452171)) (node (lf 48933703852101) (lf 7379481342685233922078) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510288929) (lf 7822320312737077985344) (lf 6510288929) (lf 6510288929))) (node (node (lf 83418980840614172431630340) (lf 3293511) (lf 7969669054559328321544) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 1008923977362178134) (lf 8781478931584518651940) (lf 33538930286629)) (node (lf 44535523106831) (lf 1008905279020367912) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781959) (lf 1135019264605814860) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346057) (lf 3391869) (lf 1044936278015410188) (lf 48929945346057)) (node (lf 3825655833) (lf 7896026202248525037592) (lf 1062977067757174840) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 7896107278036934131756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 882790748511567884) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7231862348606289805445) (lf 794689) (lf 1130517866685792292) (lf 7231862348606289805445)) (node (lf 10625756967207516209176) (lf 105557411561507) (lf 8781532965983954173972) (lf 10625756967207516209176)) (node (lf 1581121) (lf 864776895597117468) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 7896107282434980642868) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3211559) (lf 127557308735568) (lf 112710479093893)) (node (lf 130303739125901) (lf 105561572532288) (lf 127554489204768) (lf 130303739125901)) (node (lf 128107132035269) (lf 864777995108745246) (lf 128107132035269) (lf 128107132035269)) (node (lf 843811) (lf 963875880890449984) (lf 843811) (lf 843811))) (node (node (lf 117110136348821) (lf 3178833) (lf 7674593206973476683784) (lf 117110136348821)) (node (lf 103916265447589) (lf 138546787516483) (lf 9002902910864219226148) (lf 103916265447589)) (node (lf 62127843418185) (lf 105560632983592) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943787) (lf 1008922873220038740) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280507029) (lf 711652308504789016) (lf 127552878542862) (lf 119307280507029)) (node (lf 101717040857240) (lf 918817894384107544) (lf 1108013064836268100) (lf 101717040857240)) (node (lf 122610110881991) (lf 94566456623148) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 137998239006734) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 127554490163238) (lf 10134610055)) (node (lf 1026915284114751620) (lf 94568939651116) (lf 1071939182068498454) (lf 1026915284114751620)) (node (lf 46734143692805) (lf 1008892084881047580) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820701) (lf 7379562420672666271798) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745353871) (lf 3326259) (lf 138004548878444) (lf 11745353871)) (node (lf 11142328842320922066958) (lf 112163272900684) (lf 1062958370958917664) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 1008893184392675358) (lf 15772262603) (lf 15772262603)) (node (lf 8929278100447367282850) (lf 1008916274136858696) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84023517438318590189256710) (lf 3178841) (lf 1071984263790706696) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 7526983234382605828120) (lf 9076861023945032040484) (lf 34638441930791)) (node (lf 16309199059) (lf 1135019264605519912) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930401964) (lf 698136016694919176) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 221203) (lf 1134990677303123992) (lf 8781478919489890746382) (lf 221203)) (node (lf 1564851) (lf 9298167903037351002136) (lf 1044953874765119568) (lf 1564851)) (node (lf 9076798001593970114710) (lf 864786791201767470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 882790749048438804) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1597575) (lf 2056427) (lf 127553751924758) (lf 1597575)) (node (lf 1302559) (lf 1008895937198424092) (lf 9002686729286012026900) (lf 1302559)) (node (lf 12953559221) (lf 1008892084880736284) (lf 9076870070726705397868) (lf 12953559221)) (node (lf 119311441764553) (lf 95665028448302) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13490135177) (lf 3277077) (lf 1071957876786708536) (lf 13490135177)) (node (lf 22542605918217) (lf 98963563241524) (lf 1044943975268007958) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 86866653413406) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6376054815) (lf 954863184077553718) (lf 6376054815) (lf 6376054815))) (node (node (lf 12013723795) (lf 3408193) (lf 1130538762775740532) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 138546787237955) (lf 7231871364596804927524) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 864786790262095912) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 112158642389068) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 7231862344203410636812) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7379481339386699038744) (lf 7674728341350577111096) (lf 9076653869361651925158)) (node (lf 134705007239381) (lf 9297942734051098345516) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946257) (lf 1062934733338279944) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630683653) (lf 1040497) (lf 15570526240) (lf 4630683653)) (node (lf 35736342749213) (lf 954849988058832926) (lf 8781388850795878055956) (lf 35736342749213)) (node (lf 4228309023) (lf 783712105525526556) (lf 4228309023) (lf 4228309023)) (node (lf 761939) (lf 819754095744565300) (lf 761939) (lf 761939))) (node (node (lf 9887797112474035109892) (lf 3490079) (lf 1130517868967493702) (lf 9887797112474035109892)) (node (lf 24741897609229) (lf 918841539252813888) (lf 882795691481792544) (lf 24741897609229)) (node (lf 12101460473106039095364) (lf 810734799580200990) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 123709890961617) (lf 900825487046672448) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117108257235091) (lf 3424585) (lf 747672307484590088) (lf 117108257235091)) (node (lf 64324987297813) (lf 117658683949142) (lf 7674728330355460833316) (lf 64324987297813)) (node (lf 61028197523471) (lf 900819985864507432) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108541542600) (lf 116556688949326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 48930482233365) (lf 3506557) (lf 1044943974596919308) (lf 48930482233365)) (node (lf 31339638497305) (lf 864774696573861912) (lf 9076861034940148318264) (lf 31339638497305)) (node (lf 65426915254343) (lf 918828889500385324) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 936833944040112140) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1071946878649925659) (lf 2617319431)) (node (lf 417827) (lf 123158389325864) (lf 1044949472692011028) (lf 417827)) (node (lf 12953559225) (lf 9298023790048298139676) (lf 12953559225) (lf 12953559225)) (node (lf 2056403) (lf 8265060178308352278580) (lf 2056403) (lf 2056403))) (node (node (lf 43432789794827) (lf 3457321) (lf 1071971067906097179) (lf 43432789794827)) (node (lf 12684992653) (lf 109962102161480) (lf 891813885987192864) (lf 12684992653)) (node (lf 128106595131529) (lf 864777998329970718) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990885) (lf 1008911878103760960) (lf 1990885) (lf 1990885))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7969822176946659196936) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 13087260784) (lf 8707800041680603316260) (lf 134702591025317)) (node (lf 12396716465226540220488) (lf 109956397858856) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68727060930637) (lf 1008923971792142422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715094446217) (lf 864774695835664408) (lf 6789140487533087719438) (lf 101715094446217)) (node (lf 1007677) (lf 963853888912998424) (lf 1044949476047454278) (lf 1007677)) (node (lf 135804250415255) (lf 810743598894448686) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1130512367651176462) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 1071947981182058534) (lf 13355901063)) (node (lf 30239724216359) (lf 94566456254508) (lf 7231862349700968775702) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 9298113862040845713436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 864791191529979958) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171593) (lf 3473717) (lf 134155989114996) (lf 1171593)) (node (lf 11745452175) (lf 1008918479804039244) (lf 972891874627551264) (lf 11745452175)) (node (lf 44535388921925) (lf 954849989938020382) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693605) (lf 8265096218100487585864) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834835) (lf 3440987) (lf 9076861008551869251592) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 711652311524687896) (lf 8781478932684030279718) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 7516831784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856929871) (lf 1130485978969063432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269899) (lf 878288799225069596) (lf 8781541969884674048014) (lf 1269899)) (node (lf 1466539) (lf 1134990677437808664) (lf 1108013065641574480) (lf 1466539)) (node (lf 5973401685) (lf 864786794422992942) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 936833944576983060) (lf 1112522164304265398) (lf 1112522164304265398)))))))
set_option maxRecDepth 524288 in
private def p36672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c14585bb05d25622ab8d34d26b601849b29587125e26cc4399570ab1724dcabc828aab131fec37687a70f2a1b643a69360ab0f119439185bf0935561618394c0ab070dcc1ec5581801e007c38a85a3091d55fe2d2815a859f0b7c167840aaafb003c00d957b8b4e0d840af5579930e236aabbc1a503ca077c9ad92390b820444ab245d98dda1e4a2eac5d90baa199aabac53f26c155ce1ca9364aae3024c3c3c1c925851dfe3bf87870f1238e22fac4630e02162424045f38be619542fa556f81025242ab6c6210aea17c2ab5c7150b4653c2a19c46b286555a60d792c2aacf00cc01791a2aacb119424d81772aa224d2ab1c7230b8e126aab0c98710f5557e0ed83a580e202821d1c3a307ee0e92aaec8d92ab7269c44755598bba1292aabc013001e0662aaac00f0335554e12d82a105165424048449f88da127aaa8c99b11450dc603d84a286db0dc41f7836caa9f19fcaa6c6a70d8551ce0409472aa97061c35585f0aa93176c24f554789ae5516385873ea5c7068491281c325c506860e081cd245506760d0801b0339550e8a592c705464b92aa0c261009a09ca5d6c3cb078e2eb2a9fc11b02b11f7633f87d98c521b0a3bdc7dd0dbe1f623bbc77b0dba1ddaa9ec5652a771a042995539937a239e4d288e69da71f043e18ed2aa6f0aac17c55358e3209ea2cec59d0ccd08e61f983ed0d5208e214dc45108a60a6aa99c44f073954c608d819aaa5f1b743c9552d889a1182136c25900720b0413647fd8236057a3fcc7af0fb51b2e3fc86e70ff91b26365864b0d9127364e6891987d6248448c4907935e241aa95c7e90fca2ef2a94c1f90435549e35486c28f6f15dc3db552584ca0acc0154fa79f4e200c7cb54fd80c253f2a91c37b051954861748794aa3f007437b551d8e4e546e2328498aa331194036849aaa2f0c84205551586de0f6aa89c80510064ec2a88c05302b5543e13187350ded543612d81af06fa022ca85c28d2a131e644395507824217542bf5505811e232e4659503936a21d2a80d4ef29ee023aa7fd4e912ad53f6232849929f7023ca7cc92f29ef26cc43954f58f7e403aa79c5911376258e4d78962a9e311ac26e8049091d1ed637b881d0f6a199aa77c46504b62354497828d0fd2126aa76c4db0e7d26b6394874090d321a44d653e38fd24f8aa75c46308fd53a64d9892ea9cf194c332852aa9cb0964136521b837606bc0e3921aa9c740fc80181bb034e3e6c038901ea9c33fbc7be81a71ef13fbe0dd81af1fdd1ec640e87b0a9bf0d3c20554dd85a2102a3d8c7b10ccd536e3e8882ca9b3046c0ad543788a250da241c687090614aaa6bc1f5087e05a4114464183ea110c072822a8a2f1f343e386f6846f07ec11b45138a26190428b54d58b9a534ea3688baa9a3194c32582389dbb2124428c8371ed920f64178edf1db620e476e482f905e3db441e8f6a905f211c4288f6e82c71a34417415d82ba004c0b154cf84c2011c38b835f04f15336029848aa99721d442fc00d10be21723aac75509f5129e03f84a6915326bc45444a788da17ac39b84a6a9931c2c24454c78e1a1d0aa62c2632989527e236949ea98b0e4414c54c38b4e18d2a60c2630e5e0a5aa5fc39b294952f63848740a9770ca420554b98d0e14baa5bc321073d52d6010819aa967046c0cf44a188da1282a58c46b04c2015401554af898a5282a56c9b5113526664d989989fd73fb47f58666a9571c6402a848ca953261c49554a7936a232aa52c7af0ff512862ee84c90941528e26594a18e5a5252a4fc5dd09921292a4ec11d0815234e028836502bd219e43388d2a93700ac059c1ff0165526618182fd081525e64cd8978a92f11b4250549588da128aa48c46d292122de01081a282ab055445b543190d622f24a9d43112a5524e3a78790a9231cec251548f8e720a62a46c2630535522e08d8198a91315943614155938626220a1c155028600aaa43c13f029e00aa10cc68b0431521623684a6a90711b439d84a6a8d307e4a34548184c61cec14d547f8eb20b12a3ec9271107269c441547b83f2519a4a6c9c31299227e4cd889e932b269c4ca49018d0214aa437c86f120151e6341842b28ef206c4175475936a2492a39c73b053151c64ca89a7124d25ae4e1896aa8df22b44c5486b90d6254a471c9b911c525ce4c68972a8db21a44b7546b92e62634485545f83f2517aa34c68f28cf108c10d54659256261c46854638d1a14c2a30c8fd135e22baa2fc6910862086aa2ec72b0e7d516e36d87f6a8b3184c7804749a5ca204498347478e8e1b6c3a454578db61b743c8545590da26fa4d1c86b1345514e1d383ff061d514613282670815513e4d98922a89b200c983491f923e22b64dc88ac91f726e447d544b88de11c43335449863a0d12a23c5ff0ade1652a22c56f0b99510e19082b18562109c205544183e619f4106543f88520524a11487190e225ac2e6543d8436085c214815ea8770c741c1543982a207baa1bc1fb030a08daa1ac7090e7d50ce38a848e8f3326cc46a47978f2e1b943cc48f390de23ca42dc85b131e1b62a18c9a5139150be17c89c911df269447748eb938623aaa16c11b005550ae0fd8238a85315d42d949b7937226daa13c91d284b270c45b49c1939622fe4c688be9167270c4e0486d90da22ca10cc1f902960862a11c1f90431) (ReplayFast.packedGroup 6 0x184ad2808d10fa21ec48d89871272236ca8e8789051d569e383878f8e561d023c6c8330f19021e043878f26b656fcad6933f006a4d6cad3932300be0a8499795b5124a26d443a87870119569e39682632b4e0a62ad6c72d098a5512ad3c3930f4d564e01a958d8bea2676a81808c8f4f56c4997478fab5a021a1adc9370f1e261c4ce4087a69a01849af8499265e1e9c991958d0dce1b6c394872b26c21d34ad381a5010e564c1ad95d78f0e4d6aac9c1a526ca513e1eb92c3131f06ec91c83612ba10d6e9af872926c21d3439593650db61ba4373872704b611941b9898f126224dc4da89871322249446d86d9051e0bc48f2835b267e11fc28680fd23450d6e3d4936320ae136c2d195930faa53241ad8162931f1ca4395872708ca126c2dd95d7267e4d84a8e853f23ca4d943a6825b01fa1f8c8d186d90a1a263ca27847eabaf4d9426d86370b4657464009362ab4f4d94393825b00c21194ad2935b2b0e24c449789b51366264443986d9011a1ea401a803126c64cfc91c85ad06c21f6aad2d3650e4e096c03084652b32023443a887d136a246c4c889392ba15636ad2935b0f0e56fc3d393230e4e569c030958d011a00d43a0870b267d5636232887d123624e4ae6958d0935569e3c383732b3e4a0c1ca95beab3f018423285c1093624bc49a89b3133621cc451959eab4b4d7cad281a52b4e0f5c96181af03764a0c91c836102364d8c0cf85df2ba5569e9af95a52b4e1d0438495d5a6c6574e4009364aba31b64ae7c7e30935569e1ca956925055696acc87a726461c9c0308465011a21d443e887b10e621dc4da891b130e26cc4d38991124a217449c88db1142231ca8e849b0b765694ae687fb26ca558c94181dd07b20674ad38457043e1ab412a92c2ab9b1b7c3a055a584b60dcc14782e92b4a4a0c1ca93650e821b74384879526c64d843d4874d0db156962dd95a5021e04440b7923903c656a4ad386370d5a136c99f847f0a1a468c025815b0402094c96147a780c21194131872f298a0a64941837307264d94ab185c7125e24d44d9899b10e6228c3d3935b036e567e046800502f11e9e03095992ad2023224cd34d00c21194150932304c61cbc14b95852b3e0c14174936123ca1c7c24c892f126626cc4d38873111e03ac0019595011917a69ae85e90f4d57263a793608bd356b49ad85e92b7d56f639695b38e0e1d02ad5c25b00be548e3929522812b202c9b240938e9e1dd2000c093000202522f4d5ad26b61cb423695ab2646017c2f48875136a2494409932f2b6a56f2ad5c72d04c656cc997959b87260a62acbc463006a1202ab3c74f0f291fb60ea94b28f4f4d743d387eca9df11acacb47a7a69a1c1cad5932f2b364c8c3d3802d006a00c4ab39599267e48e49ad846b0a4e12442d695908f4f1c9c12d80612b920a2c1748465011e53f443a887d10e626d448d89b3132224e4a7793650e56563c37687a70db21e24ae5c79526c15726030846511ba235448d89b3127221cc24d8093011e1824ae3d59926b5566e030846504c61cbca62928305320e4c9b29563100e24bc9ad89b310e6566aad5c06110264d6cacc808f10fa21ec439891b130e26cc49c88db2b8a4c8c39394ef26ca1cacad5958eab8b1c1cae1c72f0e8157063fd839b25051fb69ae935f0fda56b49ad95c12646017cad9932f0bd221d44da89252b865284262933f08c600d4240847f0bea162cada85810a1a4d8c91c936523460d841be804b250607543fe55b588c656d22f4c72d08da415c82a8093011e06dc0e1802d006a559c9419239267e1314385848f091a12942ba85a90a3e17a433355c380be096c43a887b136a261c49288db051a1b5439293652942131499f95b5806a12042fa858b2b6a4d8c1b09238ab8356b49ad872d04c656cc9978299072656fe4039364ab7b4cfcaddc4c50945540ea818924ab73084c0b055b7806a17d2adac035090217d42c093630e121fe2ad9d5ad2b63204c9ad55ad8e5a11b426784a2ab47088496155938f4e1ea49b187090fb51fb69af935d269a564c9ae80612b32023c43d898711b61fb41b995892646568c38f958526c1568e030935d2b32023c43d898711b61fb41b995892646568ca7e55a78c6a18e42c084db2b4d568e9ae872f04c60a5cacfd585060a4d8429f91e4ab2f014cacb558984b61c9c14647ed80c25664047887d123624e423287ed2506558c9b295a32b111fb643989b32b5a4cbcacf87ed264656be39794c4ab3f567cac4d589264556b6ad693650e4653bcad19322ab5b1cac2ef87fb2b571ebc4079362ab5316042d295a789024cfaad2c175001a087c05180df01f24792ad1c72f2b43098c14c559f8e5e098c1cd8298ab3300b401a80312b311fb69b2872704b6119443a887d10f626d448d8987132224e446d849b051a0a2c3f682e90db21d2c3a693612b3b1ca43cd559b8126023c0d4802d006a566691c933f0b4a11ac385959789b6123aa85c25b036a0de4a858092ab2b071c9615593a69a01849ad8813265e564c99182630e5e531414c9283072606dc9b2809329f2561aac9d35b269a564cab855898e565622ac9c72b00c21e1c049887d10f6246c4c3893911b6563c3d79591901a4d8aac7c46504b61c9c146849b06e656362dd87faab131c9c12d846510ea21f443d89b51236261c4c8893911b6)) (q (ReplayFast.packedGroup 6 0x246c4c3893911b65474145853f05d2572a2ecc7270542096c0d295992aa6024417482f110fa21ec9b0891b130e2354394893911b64d942ec958eaae71194ab95575a69a07b402c932f22a64a0caea932300f2479439781a5003a566404688731366222c45092c3044255d403c91e50e5e01641b9829102ea0024074853f2b7955d614a82e9060e55d407655dda47257749b187010b1e1202aeec7090f5e1f6c3ea87fb064210ac1b35573854255caaedc2a10122542408a544f8e161c2499f944f26c5575615087272a1555ce39395dd022b0de4ac44087810e454c9ae81152abb11b439684d3094555661319472a8cf557407545b983a602822dac5b50c9a16e21a3c06d2ab10aa691c932f26c60db419e8bae822b4d34043915326ba56c408a8347250656bc991874709ce137c9ad933f0e4e01b40d2846520aa027496181bf2472046c154849b126226d44928105234600ec2fa936306c254fc1ed815f0d16519a5d8c6a90d8d0d1e1a384e726b606cc9614347834a02840229239034e4b0a154c5bb0b7e55cc0cf4115a6ba021c8a9934d2b62575426f933f09ce4d6c08291a300760454ad793230e4e03fcaed93610e521d0436e870926c617d4a9095de822b4d740439153269a56c4aea84df267e04148d1803b013a027c273935b08ca4154941806b0b820454393849b126224d44da899b124a226c45185f526c64b0c154923906c20f5c1ed837302f2043c0af81590b56519a154c03b0222162c1018132822b4d349ad92830b8201ac9ae80870752119499182630e5e0a641b9839326ca17ccab18b8f126a0aa4401899b11be4d8c45189a502f223fc08a8111068e48e41b08bb0a94b16ec2df93650e565292aefc72704b6479403384651256248c4c389b311b624bc147849b2b0e0dcc2dd86cb26c9223e03384650b82088424d9565126600244d3888f01cd5756aea928303b2028402480450086578aaead5d526461c9c03695df234657840508049008a578e99f92392346415496195e304064d6c5b5858b042e1a2c5e455e3a472468c82a92c304062dac10b868b0d0a18eaaf0c46503ca077c04d935b24724b0c2e08111006e080c24d8931136a226c09985810b1a162c9b1933f0e12123e235848eabbf010c07d80a1258647941109576abab098c3978299286a0e4caea55dd8d9e126aaedc06d020a03fc8d191e5014a14fcaecc2f12ba3546cae7c0eb2b8f556c49955b1ab624cbaae0c68b042d56c6ad88746ab7b4d84a978740ab771c243c755b189ce56c2adac72f09be5512abcc9b3114118c6235804f0c6154062d285a72a024cfaab8c3610b4e1f6aaacd5870d9e548e12d9522977b1d343b3498f8e821d1c38584ea8fe31cb423684cf2ab11dfe18294c08da31ba4375802a8d9f55e449b46318a4e12322f0c5e10ccd12662ef819e812b163c9b14087a6ba021c37c809505ff1cb43a0409589324d94318809526464d34ab895b30dce1bac37287290efe4d84150932f2ae21d1c9b2805f0d9e566426d933f0e024d8c41982ff0da209fc1be928303ba0f5c1ec898f25851b469b0936510661fc494181dd07ae0d8491c92c303762ef217fc70126c61b4c36786cd20ae41541b987f125060e2c1c795b5051e235c46e89b51236249449c86d12a36102c29f91e5015f0bfc05755b5a0ae415417482f123ca02bc20582e108be0c62057c2d1015e0aeaab8d3650df2415c9af86fb0dfa4d8c99f95710dce1dfc23584db0b461f6ca6487d50856058aab8c74509b61dfa24cc6f90f1d025631886f904c61cbc14c874506e655c49b28095265e53149418499267e1bf4ad9935e8933136c262935b08fe4d3204ac09526b6133c24c55718e5e098c31882992b4e0e4c9af932f0dfa1264ad6933e91ab017c1bd828d11aa26cc4398001011e0734ae355018e024d8a413c0612b0d1e1e3d9840a8c6318c4ade87868da31be436888270fae1f5421385810eee13f423e47878d9a4d3403087870df21d02318d35f0dfa4cfc23586310e5a56ea318c6cd269a018431887878e5e1cac99193652ae25664a80463180c24d7c37e933f0df64d8c37c86d10d9a18c49ad878710fa246c49c958726ca1ebcada47878f0e0002adac6d10d9a21f443d891b130e24e446d849b2b1e16ec2e095c1264518c6030846b2b32136c2d1808f091e532443e804f123624e424d85bb0c62569634095938a5e17a632b86c6810f4d7404385e8a89f06dc02e959288ff06dc391959e810f021c38395a726ca11fc3968745099e1dfa23fc0872b4e4d949a695b30dce1b943978729264611fc3bfc80726b511fe150932f26c24d9423f877f04fe0df494181dd07ae0f649618833131f0c544c78baa8eff4d94ad281a5289d11fe3a384db267e566412d93650e460184232870720ae41541b995a50efe0ba4227828f11ae23744da891b124a24e423f956309fa4a0c3ba838b29bb0b84a6e477fa6c24d94419877f2ba126464da89910db11dfe391806108ca1dfcada8923136624bcae755b5a0ae415423f848109fa16043b887750fb6209c168832106c2102c91c838f03524a0a3bfc37304b61c8c232905720aa1fc4941838b071e26a427e847f1256248c4c389b3132624bc36c877f2a3926a63b88775104e53723f8c72308ca558c2e389370fe2261c4d455a5ab32096c9b093650e46) (q (ReplayFast.packedGroup 6 0x1a8c32054cd88d65332a68c44d29a1128603f84a0a99311aca6454ab80fa5312a4fc07f293d0aee39794c6824707f4091426584ca0aea14bc263052d0a56131829489f711bc27d421583f2085210bc1f9042d08760fc821c84f7098413d427984c209e213ac26104e909de13082768527098c149448b88d6122a248c46b092120b640d882c9057206c4154829903620a2252c46d09490cb6133832c8aff11c42bf427384c209ca11ac1fb046908ee0fd823a846707ec1194831903620c2246c46b091912262358488873701f41cd489b8e6e226aa52c07d2b5d02be13280ae8eff01e43bf548181025202a47c46b295551ce033806d23b9513e291848ca88700ac374829682fb05f4015536581de00aa9b1c35508154d862689494a69b19241f5934d13054d7e39994948c631c44318535d8d5218e29adc44f28854d364c68916a67f0cbc0af532f80e6235246ec91b11b94c8e32685ec87130e2420552c3840602fa941c04909ba557a1cdc2630736523a14dc263053608ca91cc2e9033a087c07651e584c60e4c39c82948533098c14c829707125262497c92f136621cc04648d584c623524c7c7372a9125864dc8960923f247c22d47b188ca263a2d4c7b10cce04842bf459d8b521672240c46309010a3612d828c815f1d4c05751a38856102a8a9c39107b1415e12d82a905e2562a492c2631249415601881c30121263e2e0849a92ef16940f1863692df1724495c64912de26bc4bf4925872251ca487c035011d235639c959a911753dc44548a38fce2f4a2f3d503012116860ef85a08bc3179c2f047f180fe1fc244dc46d00fe17ac252488f8d0e16ca251c72d08da01d4251487b843e066a3fcc0bf05e221fc07587a79366222a043d35d010e1d5e25487468e97008407c45d983c2168602280a082ef1c2c0bb447f89521cfa1a3c00902e905de2d294ee812b270c48783ea810f4d74043809500ea454c03f92830e5a007c0bb935b289e1d020bbc72d099e50d49b195492ba5037e150950a812b021c02c935d269a11940bb809500e201cc03792832646479439380df06164d6c2e0849b126a266c45192c3044206ccab2817b02220dcc3d392388617139c3a343018366223a10dc58b007e04da06fd5a32aed02569ae808722a60d1caeb935d010e05dc8a980df26464d341858095068e01dc02c801d001e006c00c92c3037648e4abe936304360c04ae943598dca1d02180c5df0d95086e8a995990e4e096c232905720aa0dcc1c7839507164d943d48301079a117c0af815908161684a8085d9043624ac16789871326236c36c828f0e960ba415d4301a3ca1c9c12d905720aa0f6c1ac840b08fe0a3c46e891b12720aa49b0872906021d5c3ca447fa0ae41541748319059e04321a3c09500ee4794185915302ee01641a3847f125e26cc439935b22a6023401892392b7e4d6c1ca87a787ae0d84ac8447fa6b64d34ac393650e56263a1a3d34d2b32023443e891b12720aa49b0872928ae1d0204ad153250655a406f9283264605dc02c8095269a1c9c232935b0b82126c49789b312ee21cc8a9959f011a0df4018936524720d1c9614095a586454cacc80df01064a0c185934d26461c9c2328059001e006c82a808d10ea21f44da891b124a226c49c956309364d942dd8095247217640ad86350d0a03f4a1e434d8f5e1fd2185c1a5269a037c991872722a605dc2328059061607740c481d526b648e4018808d10fa246c49c849b294a5642185c1a5269a037c991872722a605dc23280592506020c185935b0b82126c49789b312ee4b0c0f495bf068f4d6c35b861b101a16049b1870906c21fe2185c1a52b3202340f1923925864a0c0d2846510ea21f44da891b113624e4ab19365012b1cac088959901fa468c10181330e821c2c3848095267d037e8a9817700b201f403c834700fa4a0c43d935b00f247940bb872f269a016400e85c1036e415c82a87a701be000c91c847f07ae0f6414a834d06b2112c174840b06164d84450c53f2b9e0aa223fc373072611fc9b2487b80fa4a0cab481772b3201e48f2807d25061cbc9a68059003a1e9e232905720aa023443e891b1272558c154936526c20e4c1eb83d9052a107c225830b08160d3419292390ff616ec06f4347a3ca4a0c3979153269a0d1c4c740df8062044406f808c868f0694397959903c648e4088808d01be16ec2e39365072657343fd4177ab6205da128c5c12ae505de9a69153068e1e9c997805902ee01f403b932323ca5664aca872705421194aa9809105d20bc443e887b26c2246c4c387291272236c24d95232b1216ec9b283730f2a1bb43fd4177ab324cbc02c928304a205dc9914251836a576a0bbd32f250606d4acc846500b2003c00d807923ca4b0c110808d10ea21dc0bb89b5134e249446385d902b6080422c825090bb1c1c04945d9aa0256a2154c71f0a7e546a0bbd239022201e48f2872f265e119402c801d003e21d443e89b51236249444d89392ac64d9415484db267e037c2dd95dd0b02120409b833d0d9a1be437e93632a364d7c3d7853f2b921bda06fc8731366228443e891b127221d44da885d08ca126c0bb84970dae037c00642a98e5e50d41544347a69a0164aba807d00ee062c0c49323265e454c15091e50bb24d6c1a393650e561c9c12d81a50ff61bb4000887d10f6) (ReplayFast.packedGroup 6 0xac36484f91dee02ccaed83f904663382671d34f265a20449ab4c9b997e012423587f9010e56fcaea81e103ca55ac1b6943d0a6e2b7c7298097193632dc670935d0442488265bc2350caa526a64dd21924fa0cf49464c0780ce14dc1108c0719c6326c12689c319a6552418a8933126a32dcaad955104fe0d1c074523386da486493e928d2bbe48ca910d221067a4b2aaefd18f2bbe49b2a1ec36d23424b04996923726ae4d4ca1e833d042e1a3c728523b83be1b2491d55dd8d5208d2aebd1a12582080c91b523b810e32fc02487f92bae14dc91d55d7a342572caee9353042e1a3c776523b9dea3bdc91d95d72b95577e1019218abbb468496095cb246e080c63455dbab96575c11086b52509575e96285c124d957563fc80872b7e32fcae9d3510a6e3bd49b385c1250d572e9a786b52581572629d853726a957062d69432ab7f01d4a4b5575aaea4ccaadec075134d56c68d084b12349526e119823507ee0fe432b8123293532fe3a38cbeab474a142589280997f1fe40438cbf00ea01cc8f495a3258d32fe8f487f9010e525c4d792c703c20794ab5933306da568c94382212b524d449b8923d0a6e0cf465f55a984660c0c2288292ab4726bc0f2933303c206949a8846500ce4a1c8d39327247a0de40888221014a00dc12d81752aa20032a29c44f28a5566e9438221258d553e93d822125754d7693e82212579319628394ea98c7019c29b919b263e567c05280e9111a556ca3a893317bb53ac366951a8ff356a4ad180710ff2004c0cf819b08a2566c63189a7008a010c02480872856195432586a926ba16c4aa791d1258a488495f85370b1631945ee55a9ab461fe4009959b18c60114021808700e2067c0cd8451134e50ac96086a926ba553aacdc07118c6269c3fc80490026021c82b81db0336067c228935d285556668f184ab23c1318e3fc8049002601c404395992b36568c0cd819f08a256a402280430092021cad7918323c2472c283942b23a2192c32b8203042e14ac63155af8a6e4d42ad4d5a300e21fe4009819f033611440438049008656640228bc718cb021ca15864b0cae1aa410b852b1dee3194773824b257e141c8c855a381361fe2accc0712b31567e8cd8507263d566e0389496a33b4cac283919cab33525cac4d58926a1565625b9342ab230bc42b0828b11ba25723fcd55f0ff1562e36795068ff3021c3fc958aab1f1c1c39f558ba58e01c4a4b92c523a251cc96080670a6e3bd42df92cd0e560e6c95d94ef1266556c0829191014a03ac17482f1259254bc4bf558989564d0aabec3630b5d55ee283847ca6a713f4283850b267a4d4cabbc711091955d64059372a8e74b1425892c08ff301c4a4b955f0142074c3fc8087020a51cc364954eaae7515c4bf543d87520db491b91a1287a4d5aaa7d23b2a9e536c29b897f23ce472c38587090d6a47842da858b1dfd553e8f1934f246e468429d86b504064d54634897f2a461c2477f858d26ad51cea4b80870d924d44aa7923b8d723bda60bcd652a1a305a3fcc087135e415c385848d09fa26bc82b870b020a25fc3fc872f0e851fe63fc932123c648dc8d0935500ca0294101803705e214ecab947f9a8e612c4a6d91e7264a48ec8d29369014a080c01b87f8aae703ac05f8881111955a6062802aaacb046ca98819f08a2558e354942aaaa71a142149528aa9f14dc8f4550d8d0a085aa6dc5370a6a47aa4d7c9af26cd519e183944f8e6a0a5aa1ec20324670cf46215057a0ae4d3c2559340a0af12dc258933c938748cc101919a93730bc4a33828e936b1ab431c49b3913e00324d7c4b126a126a639d84a4934f1cb425249a581ba217a4cdc70f135116a6a2585a893270174a86498d80be554a4c3c1f928790a6e0fd829a930b1c7c82b425180da09423a4c7492621260e235944e9303078cabd497f8e521d0a4bec4652ac5045603681148343071c0d049679036536a490c70b29d908360f9820c844f07d4113422b83ea08aa412c817104909c612c827084d70964135426f84b209ba107c1f3041d08460f98210841707cc105447b88c611ea23ec46308f908b60fa822c845307d4114428f84b60a3a144c25b0511126e232849a8517096c1454835903220d224bc465092d1276232849c8233248408c490d92422432460c921118122d649088b4922726344894895931a22524a5c98d12cd246e4c6894a912f246c44b486592362192449c91b1125222648d888890fb246c43e4863930e218a49bc987126d221e4c38886929326944a44941934a250246fc9a511bd21864d78860927f26bc49f48fd935e23f2488c9b9122122664dc8898928b26e44a2491593862452481c9c3120523264cd88c892b7269c4ad48c7934e231a440c9b5110121664d988588db3264c36c4649930a19224bdc97f0c91245e4c08648922b25ec324491393061922488c97d0c910fae48b83ea91ef244c1f548f5922a0faa44cc91107d50c7e47a831e912f23dc18f41199132046244ac8970231218644a8118801b2184006485990b20032431c86300192196432800caa931c9c03695358a6e546aa91c1f92b815476399849e8553019c154550b8c3a553aa83c06d2b11209e25a882686e311b41b8550184c254d23dbc81d0f6d09b637f826ca9ef11c4a8354ef80da54723aac46f0ea9058e40d81628c83)))) (q (q (ReplayFast.packedGroup 6 0x3a405f824125951fe69ab86330952021c3f69549126251d425384df020a1fe435a860b257e464401d957a8ff3552449c88dd1266556c393853700ca4b2c27e87f910f6141c28291a90e0e26b43a091ab0dca0bc43ba828f062e560a43dc065233e029428580eb268a0bc438389ad268d1fe643d919d0a0e14143fc487ba656204440593492b764d2a3fcd1a910161c1c3c791ac8fdb019431984a709be134c27384a9010e4b049a7933d2b96204c9969357013204148d080a50076141c91b87ed25023bac11095c90e5226b437c86dd29d61e5449182e90f4e039a3f6c087267a468428395312aca1fb41c7839528564d6432586570a563cd43f28f28894f1fe42539473264d129e253887b0c65224e671855e8ff3129c31987f926ba21ee9b384d126a11fe60ed9366894f49ec9a984a7264e021c31985f908e613a403a81050ff212a40328892894f18cc2fc927b26a611cc27480750952021c25387f9264e019412d810510f5129e31985f924f64d4c23984e903b2129a93dc0870a6e50f49ab9473257649ec2e081b317bd51ce3198067010e14dc25495491266556c08289b5ab3626d2a1ed35726bb4c9c04380670a6e119431984a904b6552449989392ab621929abc09f0c654d4e9a18633098e4d42965d4ef29fe1572961c58b08f948f601f80a50a0e4b0a91bd1a1007648dcaeb858b017e51f423e486580e204148d380a501d2087c0cd9531021e48f401b8864a4ff1a0c4144eeb8bf2021c9609281044249fa670c3f12a51269e1c5819e9127469cacd92c7014a141c35a80e9112615724aec3610b5d21ee43d91a69113157405f888912b921ee283803b014a118c4d3887b0b02162c43f923d017e011410094d8934f118c052850710f6248c23e487b8f4e2164074810f10f5261e409932c82df05bc42f44a7894e55d2446c6810a511fe629d94850e664dba319cce1010e2234319898700e61fe48e789a923c647a4ac294db134d33864c380730c6622343fc8ce10142012402180451352021c77595852b92269a670c98700e626a4319888d0ff2021c9438ce126a148d60a2812299c314dc4d3c9a7178d32fe3808480930f1d1c4c349af82da05ac66349a79dea05b40b58e85246a33824c3d1e92b7e021cad79327010e223431995bf130e04144d38bc700c65524499955b135e26d607480a5234d26be319816b1de9269e03192c1234208840528bc701d2069c0d987a7246e4d3c4ab804526a626d42ae49878ff24a1a319c9a70e8e18cc03989a9111a021cac48049014125de1f683a691230124385848c8c73210c67d46338e8e56fc04387f9111a26bc3199333250e4b1cad78639020a469a31cc22100c6562405280e91122232431c89770d5a48f40d3820304a518ceac480490142006c993928700c60de408293512b364b1c8d385370362029407488912aa205d4088923d0b4a18cc0ad8685130d26be4468087197e26bc8f491e72b7a12c48f14cbf997e0124946c073014126be44680870ff256fc4d78cbf0e164a32449c89312b94a3604395a328e6088403189af12fe0414ae495b1014a03a4aad893311b249fc258932526d21c9c178849d051e05b45bc8ba108a608ca93fd34f2b9606cc5f095dd16f12dd61108b74a4fb108ca11526d889a08ca91ac4510465379e19181229937386c0b98de6980f1cac1a64adf80e61cbc14d488d820a223256ec3270245223644689a78e8e47a2446c7f9180e269c0f08087034a326cadf8eeb111a46848c8853704422b7c5708ce10136025c65b488d810e1fe460389a703c2069464d95bf111a118c7758063014a00ec2838add0a6e48dcaeb8111017e21fc4418859231f249c82bc6d329d52b7623180631dea2b7456f8ae10136025c65b8ce1044205bc960885910ca248c49c8bdc911b3bac031919f246a4afc99e80a5022200dc11084650a6e03a44468add10bd3c1eae380e89dd7463c940927f2bbe029401d85070a6e019c05f887f110653a44938bdc9937326c8f495bd2b31326eadf8c9b00c63bac2558537233e48d495f80a5006e080c11080e9111a224444088c9017e15541294eeb80c64cf48d092c12bae00ec28380a5044202fc43f88850f4e2324074855104a5326e94084ab24fd269e60387f920ae473c8f389a723c617048f48087197e47848c185071dd6479c8e88c9b0d6a1c1ca9d8f06934f01d44d391e8a39716c432e852aa0af472cade8087180e32fc3fc9057269e4a14962853704423bd467085c704664dac22886caa0af021c8e595bd180e32fc3fc926d20ae4b04ae5822124fa55ccae4527d9dee5774670526d810e463c936928124fe1ad429b85071dee3b9c91dc6810a5648ce32b86c2a44301cca33521985d20af422b8318a397021c3fc8c07197e56fcae950578a6e170477a4e538b82170c9ac4ce392b6249a65fd05700ea269caca9366980f012465f8c072306338c0f081e52ad6472c8e891df23da0db4101833d1886548c10b868f0915338e6038cbf23d21c2c64dd1e70ff2473cade91e30b82021c4bf94db1de9301e65f804908d606943fc808719361c2cade848f19c607840f2956b0c56548c1b6943d246656d429b8adf1ca6025c6af8cb70782301c95e4ce3993656f491d8cbf19361c2c0438049091a123cade846b0ff207acae0813f19c614dc77a8adf012e) (ReplayFast.packedGroup 6 0x16c15193bf294a4ae4019941f06021c2c9ed9319035e479c1748109280a14ec25c80ed11160232180c3a522fe1dfc909805b294a4ae4397941f263206bc11091e705d20c04ad0837301ce21cc23f808ca3cf529495c83a522fe06bc3bf94c10102479c9f951eda94a4ae43bf872f283e4454888829901024fcc8f191e7a4260e948bf805b0212501425991dea3c70e948bf91d1835e4c62180d41f0efe484c04093f30a7e1c7c1d2917f294a4ae439782e90602501425982a91266556c8e843018e8612a42709319060250428f0d41705b60d1a8efc92f0551477642c887f018147460769318a39f00fc19c826ea35b139c023955ea35701a41bc828ca353258c4bd51a78e2e09e28d2c321089e0e828d0c6db2929467e06a852ca33b0544a14519b8302048a8c8c04700e6305a1a3c70d04ed039e03187a72af20d1c07351838caa1b0a82bc0410e0a3c1c19c892d10ce09ba794d4a328093c1e2c584809ca71704258849a99c71c14a7294650901305e397870d1193568414b827926b609da444c71904f10e960859405182e5044464939b2442507c07f92130a76222403983a524d6041498c91c719c64f6c255923d282e4fcc43f94c10fe21e9c17480ed2571338e464939b2b6a505a60bc8890952394a588c72f2a892226464939b2442507c03980ff242622249f98067055214fc499955b020a471c0528ce293871c6413b48899e0e042ca0288c927361cec039931911121ad49b0941091130e949359319040603fc909940511924e6c910941f0a7600dc05280b500e6222427e850727b60124263848b1352548ca858c6891930e9493580ff242633d44e1941102160414a029319238e06fc10186b5006e3ca49f98c1716224ae482b8221110a23241294c1781fe484c67a810b280a4c6408291c7138650441d2926b037e080c35a80371e524fcc5889057110a232412b8c17230607641e393bea3072daca868bcca0af0e949358105238e00dc07f9213014a4c64101810b280a48f405f93db09fa2244a0b4f29814a0194aa48537126224cc440955b118e02f4075921904ad2f7616d82769387270c5ee4f07820a471a775c04704e5394e258941709464fca67ac4a917bb1d1ca0b49b98a761c844dc43a5808a0e94a0881e117ba4fcc03a84d101412f761d29411008a03fc909806702160414a029319238e14dc67a8e53273648845ee82a9283d394e1d294110216501467a80ff242614dc08291c72632019c0228bdd2a9133d6255941718c705dc9ed4bdd814a24ccaad80e904424ae4aaf89c389ce505a1d2c0ff242601144e192b903a62f749f9806700e2042c08294052632471c35a84b10a6e02941d28c6327364884a0f82a91266556c671c0eb05d25304a0b4c638a6e12c4965850727b6137ca0b4bdd80e20284588c4d3282d270e98c89c3021650124e1d41701fe484c1108105238e02944e193f315bf01d4aae49c380c612c429b85c11e0e125a467c89f119d26d60a4842912af1a3ca11487b808212041378581267d14ce43a8873294e1e6413794e505160a342098333055610f444c8905070514b6296864f0a651fe601f92c28f63046c9b29530861b0c34a274175822206ac0ba463380d61ec2253c739297d0a6e14d84a7010e270c8f1935710f6473c31991e70b824884a6d8bdf03664742319c63305361fe243dc29b094e18cc43d839b23de47a4a52880b23bd0b5e16b87530159219601d85070abe25644ab947529d22f722b0c32106cd0d6e39c829686530ca43db429b894e18cc1ad932f05364b3496384e7100e4b1214dc4a706b64cbc14d80730c6612a443284e70e5e529414b8adf05d2561404385370ac24dac4c3928490cb0d6c43281e50c66129c9978087053601cc254937300ce14dc391951b1266556c4da95a9130e4a1a4dac39124720a4a432c86526cd261e11085c719e92196253835b265e4dcc14d8067010e14dc23286330952561c2df893312722c44aad809f020a21944da435b8c660d6c95e92c709ce204c962435b8536129c31984a9130e139c1ad4561ab6615821adc0730e5e0a5c17480870a6e519cad9835b073656a42b092850d92088435c8cf68ac314dc35a8c631266556c4ad80ed0ac24a2c3cf928898c7019c15484970b824a2a1adc72f2b6601cca33829705d2019c29b8c6326624cec99b93352b0e1c8c3cf874d06b5318e404881326d5261e31984a700e60a6c63184dd010e019c29b84650952519c9a1936f055224c4499893928ea556c4c34c638952519c9b395750e720e6c14b82e926de4a1c38f8300930f12a404f8105136a469c432803b0a0e415a2d6c5ad09210a6e319829b18c502b605682648537129c4e1935126ae261c39792c100e652949979281053608840d98e5316f503b603180ec98c7318c9a884e7269d318e26884d326cd270e253807329051fb639495b281db088407644a7894e18cc3f6887ba3ce1fe627391e88fdb129c8ee8633010e1fb48f191d10d6a12a4082918323d2137c8f085072596536c4d68709101a47b23f6c63309a647a2253c0870c66129c26987ed264214dc26f931f09ce4c9425492bb0d6a4d5c04c81052b3e466c052803b1112318c4e1821f2a62553a3f6c0650c66129c26f84e70952021c3f685372a9224c449988812ab61fe49629341020a4694052803b0a0e)) (q (ReplayFast.packedGroup 6 0x175e38c85d68a670e948bf8f2925824fcc9a2939b287a4ddc14f80030e5200c4909805b251214cc0474f29a68a4e6c1d2917f287a4ddc14f80312426016c04585338eae000c43994e90f3221d4a3a934527360e948bf943d26ee0a7c39483a90062096c909805b221e444ca0f93f308ca1c9caa494ef0516501417480e10f2a217c36e81111e5214cc38293daa83f507ca0884cf0e8d507e1d2917f00621b5c37c870b283d50f600194298e1a26b2a0fcf0727b54dce465826ea6d701448f1487b8e0a21ea9b2c6ab285548de1d2917f006a16042d3923709014d763d9832ca6b7501439f9359874a45fc02d84a9098a54d49f95357809656e2073c22101cd232638c805511914d4e4b685c8a69f013c245534b8e320154248534984ca102a36bc9ad000505bea8d849701d21b5c0b7534580060c1c39a9417135a4d06a978002a67f1bb436e87daa67b00bc047533b82360d740af533580a20d948d3533186be09e22ebc055091d174e2eb85d30ccd000e001941685bf0b7c137532d8b4a5332995c70b09ae260a992c055182d4c7e02995c09307013c4c152cb9292245a961d4af27b5318e1d2917f097a12e46319410a50331949ed52198e164a028f6c95b10ed478e38691df86ba09e2180c33b0601248638294ea91171cb496142258e4200bc11243018e0609ba001c74712424ddc90c84a9074a45fc00191c7005e222c180941f011e21d4a3a8c6523be4f6a632c70518c924861d2917f0006471c180941f0eae478c38d872d27e624848f69404a43350143ab84cb27e647b6a0f871f074a45fc00191c7005e0c04a7e853f2431478e3868740a3bf13149f991d18e3e2482794c4d70e85248601791e291b31204467c92d10fa023a445c3a522fe017c02d939b0efe484a16fc8cf026d000e084800281d71c8414540a983924c62001d40501524efc001939b01d60b7c409941085bf0e948bf877f2426016c3978301283e24849ed8035011e21cca7482a927e6020426794c1062a3ca2075c3a522fe12e425993db2b5a4fca001d3bf0602507c1d2917f00be1c8407e92130a760bc414588d911b6556cab080eb00064c8404584b9097a07049ed941102ee49aa076c3a306f234fa054d4050602507c1d2917f0eae02a422e93190f421ae4076939b00be0b7c99243578d0651da16fc7210a765642076d319280a0c04a0f877f294a484c95c82330a76088464f40a9a80a1d5ca0f83a522fe445488880a905b60b7c9bb803306ae4e6c397877f294a03b490992b923be4fca1abc3a522fe50143ab80a905b64ddc01982bd0602507c02f8721011e0e948bf805f006621d443994a70f3209ac146832f25950a6639684c5286902a6054829906ae47b4996939a86af0e948bf802d006609dc9bb42998eae02a4180941f074a45fc88a91110db61c349bb8033263e4fcc076932b273503b6040829881530c04a0f83a522fe02a41ab937700664c7c9f9932d27361dfca52808124264ae4a6091d100b614ec98c82e90122222c076532d8602507c1d2917f26574c84992c0fd24254c86390805f044b0bc40479509051502a620683ed07de0ea4180941f074a45fc8879113001e00b4027804d00964f6c9bb926b0e0a4c7c9f9872d258202a49cd805f0e42024443a8533294e059413783a7065e0f52054c70504b2118c1d2917f221e444c3bf94c12b42529490982e906e64ae402d8111012221d44399475294e217cabc80e729d6120413780a9014e05e434f82250a06161c199934ca63f0c04a0f83a522fe48e638f91e38a6a53f2794c3011a96210c6b54301a83e0e948bf8301005a505c3ab8f29238e013c026804b27b64ddc935829f05461c149cd93bf0e5e1dfca5292132572016c8f1808d08fe21d49f9947509023c1c2c794112842133ca1a523789765042794d417005a003c1d2917f1e524e6c14f937700aa01449ed926b24724fcc91b940523c206ec98c52379e524e6c91c93f3074a45fc9629411038648da965c37307a94b162708746a587132c1b85239a5820e948bf805f247202323a2c72d099e1d12960c3a522fe06a40e192b90fe2504291cc87528ea528ca509405099e141c3fc94109e530e948bf877f2982484c174805b014a22849f991d1011a21cc3d38f28a3a30e948bf91d1074a45fca5287f1277e0734a084301a83e0c048e38cf524714afe3968742a5130e948bf84b3095e5014942d54727b548e61d2917f2472505c93d9377053e0a8c9cd93bf294a47468e892b8a4f70e948bf911522221c3413c8277084e49ec95c928727360a849df82cd25094a1e03e8c16a50b49ec95c81a5222a44441a5840b08ba0e3c1ec527b874a45fc0da81a9277e0d749355239874a45fc017923927e649ec909805b011a21d443988810f4e4a14a0b435785b20d5c1395285874a45fc052805b250a4ddc14f939b010253041748f2981d614ec79452858e5a0e948bf802f0e1a09dc15e80c109fa4a049ed8507280a132c3a15281898a123293dc3a522fe00bca0b877f27360a7c02f82a126ee02349df870d10ea09e4a3a835f28421cb43a295ad099e4f6c2fa9410a47b1cec14b5239874a45fc8f09405246f479c90cc103242547be166840aa3cf00bc23f51e18e3e01840178535125e546a8efd1e308ff016c8ef4301874a45fc8f09377053e4e6ca0b877f2426) (q (ReplayFast.packedGroup 6 0x10943bb8b7501ca38546ce8c3b134a38da5bac7771b863c6c63c8f4b134b02ec4c1c765238925e605d8765230d246611e8c6a91a71a14a94487980fe525a3bec44907a211823a5c05f096a1c9c04894f909351b5e0e995308dab1c34366c04704ed1ade26995bc8c3707048e785839196000229cc07728591426393828a874b1f6c3ea83212345037ea7d849a817b047419640a98b4e234a045c0770e96068a001d4170006022c28480fd238e33d41d2917f017a4e6c02f80df01524ddc019808f10ea51d428084cb098a4a04a024509a7e61424001808b017a4e6c3938cf5074a45fc05493770066017c06f80db0efa443c889808f10ea21cca53879929ca09bca83828b08260c7421e82ab0a67226447682f88a13505c37c86d68a0301ec9af44598e52531a186c035039a0bb62f385f485d7163c65f425790d6245a0bdc71909aa260a06fc08b00060e948bf80bd27360a7c0549376817b01e418640a9800650a4a0b408b874a45fc9a2939b011602a414f80bd00a24dda054c3a522fe02a49ed80350116484c02d80030a02023c43a947501be05ec0f194110bea508419c941682f7505c9a2939b074a45fc909805b0a0202a49ed8035011e21cc3cc817b051a0dcc06f8875294e022c9b5937707ae1c14197826e82f7037c28083a522fe484c02d80a927b600d40478875294e022c366941726d64ddc137832f07ae0e948bf80a927b600d4280921300b6023c9a2939b282e1c6c439879906e60a2417493410e81037e28083a522fe484c02d80a927b600d404788730f3221d4a53947508c6022c09293452736096c88791152222444c9df845901be0dcc1d1839f064e0a34a83828910f2059418d83210d9a4fcc17582ed0902505c236807f0b021fc40af941102f601442c191c726ee029413783370a65037e22c80df04ae1b54a1586d50116046c28083a522fe484c02d80a927b600d404788730f324d149cd80030d56067c03f93f30e4e1adc14542578116037c9df81a503ae4c64a0888790a020e948bf921300b602a49ed8035011e21dc463887528ea17d4a1085390902022c08d92370a12186c30583b304ad21e60458501074a45fc909805b01524f6c01a808f10ea51d40eb94110bea508429c92370a12046c22c88730f324d149cd91152222541c9f9941708da01fc0bd94a3021905ee025935702c25144ab440dfa77e14041d2917f2426016c05493db006a023c43995790f324d149cd92b9022a0de406f93f30e36505c0bd93bf268a4e6c95c8379074a45fc0da845924264c641198b7488b34efc28083a522fe484c02d80a927b600d404788730f324d149cd800308b24ae41bc82890d6f0ba43cb445988b21adc36a84530f2e000a35bc003089e1e5a22cd3bf0a020e948bf921300b602a49ed8035011e21ccabc8799268a4e6c22c92b9022a0de406f93f30e36505c0bdd319034a08840f6817b099e16ec24f4459834a4efc28083a522fe484c02d80a927b600d40478877118e21d4a3a808b0236075c98c94110bea508429c8509246e1adc30d845904ad218637687da8c37022c100861b02c11b56045811b0a020e948bf921300b602a49ed8035011e21cca749345273606640ce807f0b764fcc393849a8a1314e428083a522fe484c02d80a927b600d40478875294e022c19785088c370e948bf80a927b600d4280921300b6023c43a947529d6529c045805100964ddc8e380bb29c914e605493db01161c1499a93768a6723dc430885e8a1309bc1b293768a030e948bf80a927b6505c25c940509764b14a0840a98116014c05e80a9282205dca0b4175812a238416340bd81164d149cd83a522fe0a7c1509377277e478ca0b40a9817a471c0459417265650146318175074a45fc054800082eb505c43994e9017a471c0458053268a4e6c909932b280a318caa493f3098a57044069420817b02f4a0b4113aa420a2a05ed213074a45fc017808b00a64d149cd805b02ee504408993f30e4e12d405e84d7280a4d6429b893929fa21f414f808d24f64dda05ec70b0179044e38584c5017b25fc001408ba68a4e6c1d2917f2426016c93580310a664efc15081c1011621d40ba9475257202f4366872727e6505c03f87f128224b0c074c03109763c1a05ed213074a45fc02d9345273649ac0188533277e0a840e0808b02ea4ae443994e90f3221d4a56947505160a3417582ed06ea505c05e93db08c6044ca0284b92a924fcc3f8941120ae3c1c3fc93770df2141c07491c70987013413b411380060e948bf81c10062042498c91c70406044ca1083398e1226b2089c58f067a04e205ed26b268a4e6c1d2917f0062484c29993bf0542016c0e0808b282e02f49bb870b00061ca443994e902264d6a05ec70b00061ca41d2917f0062016c0e0808b10e653a49ad83a522fe00c402d81c1011621d444081092632471c10180a5017a0af4104417590e655e43cc887504b646ac1bc81110daa0a244d2817484131c6402a8276822721d4a5383a522fe00c4001833904de505c3828729250903a61d2917f24d600c49a2939b0a664efc150921300b60704045887912f221cc3d394e910ea220412d910f22260af416d91c7014a030405e885f09fa141c28085090412044c09393db1232523c32484a90a72552407493f30d3e1a64261861b282114ce9358533282d) (ReplayFast.packedGroup 6 0x9fc072878b224e47cc9029559096a47fa2b6c315130615a42b590d10ada3a447778f1b1c2a3c8c795843d0d363ce43c58c630fde468c41a456d88e6107c90985490ad6260c2b48473062a15b486891190cf2205c4de8da71b72370c6e48dc5185a17f427a869b0fd212542b781f312dd26f633c841b0eca2dd441b8f5b0cf21efc41289bd1292145428984f508ea3be25bacb75017613d46358c4f190631f423a85fd0d361fa424a856f0a1e17244b58942a2333d2c78a8eaf1baa3d647b284f508ea17f4339869b0fd212542b785c9223225b24bccd0f1e9a375c71c8c9101ca25e2868c5490ad615a44c18473062a15b44e28f7108e615242b5856913060c542b689c525861ddc8688dc50eca48dc63e810901761d1c8e250d188e615242b585691306107c18a856d0d4e1b1431285f9138a4b0c3df90d10eca375a961c5691e7127164e2911b906e3cda4e2c8b3106e3d2c7578dd51eb242f435084f508821f9c3398475106a271488cc9450a2202d405d8cf5191d42f67a5878b1c6d22ce41b8f148adb107c40d882d28ee1f243e787b90eb21dd424486e50ea21d3c3fb873f11661a9c36285f90c4a434440c90bd1d163bbc77c8f01263211043f384f50ce61a8488c911b106a199c4e2856d122142f685e92c31d3542f69ab90bd1d224d0470a50bd89ea42f29abce251d3e4d063c587e7283142f633984750a1e251c4b185910ada199c85e8833216d434678b8f4d1e723d6c5fe84f50ce611d4287894712c61664092812d28463242459c49f11663c5c7588f4d1e723d6c7b384750fd212549e448b3903222cc22090d11dde3be47848f0126321f9c27a86a10ce615bc41a91191227244c4e550d1a1a24b0e78d8f3d0fce11d49eb50d1a1a23d447958e2b08ea1f9c3c593dca1a31fbc24a93412792385423a8e2491673a2c74d8ded1d4a1f949a04473930615a42b584730d06109441694770e1e1dd437686e50ea21d3c18a88b30fb63ac474d8e8b0d06206c3fb91cf093e3a943f292c2916715ac2b4898308e61a0c212882d28ee1c3c3ba86ed0ea21b9440d88b30fb61fdc8e78f4d1e2e3d9c24f87e921a14d164b18590916711cc21285690d0620b4a3b870f0eea1bb43ed84730d06473c4c18473084a1a0c41694770e1e15a43ba86e50dda1fdc2208819062a1d3c2b5849f116638ac6e48f411cd21e2c15586a108260c743f393569167260c23984250d0620b4a3b870f0ad21dd437286ed0fee110440c83150e9e1d443dc881b0ad61a743f788b311f24d149618e591b72382498c8413063a0aac9abd119139b273441a52c3a6824b0a9a2cdc31cc6104c18e83af068609a46bf53418f1643c624a93f491671fbc34e898308e61094341882d28ee1c3c2b487750dca1bb43fb8441062a15ac3a8881b116620d498c90f12587434470f50f18fde1a7422088b3106a20643c58dc31cc60aac209831d0c0a02540f890f10d7a4b0a98ccef90f163822868c49521a24b0c35e92cb8c0a4f9a961c6c50b37166c33344738ad211cc944cf37250b20dc79c4c638d4212543f785fd0ade17224dfc68524f911ce631928509ea4a247388f7108e648dc647447393063abc2208819082615ac2a482010cf602ec4df8f590cfe4b2c2888473258622ac108812502562fec31585b10caa1b12961c1f313063abc220881908260c7496152cb83e6104c4c18eaf063a250c961c09505560c5471b5289a50a318c94492c1906e39ca944c41b0eca19e427a854925121f0441289bd1292145405d92b9906e3242944c41b0eca19e42a48685084654a405a8515129226f43e08824a50b318c2b4856b0a923be47318f4b082619e43b292851e7a11d43e28825137a252428980b519ea2dd2942c98318c63d2c2b487770cfe4a148e7c6a7239d4a1674d8f4d0eca3d043f786cb0005471e965850e937f19cc20991c70eca1f1441289bd137e2524436850f250211d463551c78ce63c54647847501764a048e38510a503104c33980bb0262084293dc0f72ac549ae315867f0d8948de342842324270424a94520b8a2a471c10851cf8c3a1b12631c56b0e8e318a8e6d4310459443e9bf8dbf8e5e0a52631c5691b7e260c6d38da31a320eac6e184f50a92375c22091cf0206117418a95631b3a318c657827f221e473417d91e391e625528e7cdc3062a1e5c63193b8a39b375c63186a10a8921a643489baa38f252445851a392e6272a8c3c71704e9461627d8666a2ff0344a94512380a655da5f5d123179e183c5f551238c32516288acd670782396265fd461069126960288272930711242b4856b0206042c18b81092ac626946728ca30e8e32bc67a8c0f19de02ec6778caf224602245bf877d084a1ddc4c18d0c98c736743c58dd6934b042467a8315062e042c08185690ad632fc88989a523ae44946319184a22715ac3a3510f9b3a03946e150579e96039471b4cbf987631e40728747197d3ca63868274997f32fc8924cf58d0a51ea65fcc6b184230b4639808916e21df42128777191e1d949034c63840608f48e68cbf01762f5c6ba877d07a210948fa877718c63cda65fcd1917321df41e8842523ea1ddc6ea8c638546481c41191e9266a482a5bacdc31e3602ec63c49a5934a1df44698c6301ca370c78d8c7916ea2f8a631ce151b3a30ec5d38b75817608f48ca49a58846))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c13a55ef8176083aaf6c6710ad9572ea2f804b18d106560c8819500551f3e1b295ca8f931f243e786f6abd711443558197046d57a637386db0fb5579e22881850465579635581870469578e3f284950b9257862a1886b12e1577e3558187046d576e22881930465575e9e5916d095e4f7a4f5c9ed048e27624eac9d5048e27aaaeac56f0c021652634c69118d1574e3488431105954d63489534ab971c5c13d51158d224452ad8c14b2a453bde2148ef6ab2315bc48a55098d0a1b1aa17c843109a3c6299cc7e52a11494e342943ea22b052463442cb8596445290fc0d328bd4456481941698d310c4a1149039086215478b452588621494a2f48f9907e3aea292c52502c52396072878b05f111ce35386250d850dfe3e087c31e050b2ea5f8c6908e65644165841f084a108c4728db91ace31ac72c8f15078209a43e089c506fe1b243158f010ef604c499c89a524a50dfe20f8e59084631ac21283d11d161b24315862503c60774780877b243e3c22165d5911ace5724174847318d252fcac888e505960f4c1bf86250efa3a2c13f86cb1e2e3c243f383b502e64a5cab9938086ff52fc63484732b22498c47242cb859631a4a5f84732b2223946dc8d6718d6445472c841904d227143be83150d923a2c704862b0c4a10fc13f831d1e023c24098817306820dfc48188f891ff1e2ca178834859731a4a5f84732b22239410c868519ea508c0a482cb08ba3c5cad888b285971a14a118149028e09cc0928cf5016a08646dc8d67222a3c0472c84130f8609a4893933911fe1dec47382cb28ed572618a8e0891cb36e4ae48f0f084608646b38f01062a3824155884b1e2a1a44a2f9423016a04940a48e59082609a43e1912711ca0b0aae4cf0f048231aaae3c739052957063ac95ae85971d6416555bd884a1df2adcc4230ef956d647588e0ab6356bc230891903c6149436455af884a51da4e0c6a5088e1fbc4e0559188e65644a5f55a9883e0f4c2305591ab2220fc3be83151c1a1d1c18a87971ad63a3477e827f01ca1e149c892092b4701e4149559f85561d8c05d82c6ab370aac13f82f4ab330aac07282f8ab2b226c4d4839ea40f4abc1109206ab231094ac1c849107e3c62a68c62b0d914ece2b486c8a403214c41f8f12a3c721244298f10a24f104c13483c106913bde0a482149ddb1c4c13b497988861e1435184f501ca25e2703c0e50a8b0be48f18544923320b4a3b88618e1e21843ba4473923231a4a5f8473224e091441f8e071b7651a43b18ef29c0f381c2118685284633d477688491e313bb6416810929a1381e21194691c0e517c10a95291e221ddc3458eff0c76184c3df940f0ef60d849d983cb1ac9381ea348eed062a381c08480fd1dee1d1c2a780e524012466239883f297e2f4c11e8c6c88e752fc2398919179d27060b98835138208b2239cc69297e560c211868528465624416847329a156264598f16ab073c3c1228bceaaf7025447082c4aaeb23c417c557380fa0a4a1d5c413063a0eac134834111ca0b2a9abc71304e923d621f81f511ee23d448388ef26ad23c645f88f085e709fc1795565883e1df2a2ad53b28aa08428e7c67f239d5576211846090db23a44368210aab709d4aa7c7170e2620c2a34c0d328d1551615582c6aa771d9433c8824aa6b10c4a3b552188620862472c8fd11c9145627a8514aa1315bc2ff85cca9ff1a9c36354d18d8e1b2435385a70c6d31a6a688c6910aa3392148c2912a65536e43186d8a7e70dcc13f83b526fa4fcc9dc54d198d20c5c66954bf99d2526e41f8ce498d30c5c6349416a8fb03fc05954738ad21a0436140c7819a031aa10c42f2841031e063802aa8b30c841b5544f8ad203543b791f2a6b7195c2974c69847e31a49ad543d8a5650b6388848e98d326c4634486f90de25a2634c247047e31a2a10c6831059507e27a850ea82f4f6c75d5411920e22eaa02c6250d914fd638a848ca7e71cd414a521f82e604c490f5359906e3af24d8c42d26b1252e4a589b0a7cf15e409153db907e3afa9dfc6a70d894e6e4b4886f06914dde45a8968a6b7215463553598d0a45fa634cc6928be2134788535786fe0884179534190923c5a98cc6a301ca08b2961c83710823c4293dc0d128bd0e0613f838098d303446345263938a1b2291bc7e71d0d484e35386250d8947fe27a8544a3e748cc29751cd8f7e1f0472a5127907e2f4a88cd4310a8943463549436a17b0c7413f88f511de0bd24e6c8190fde0c744e6505788a649ea5f5c737093d171607286a310321e2c2a2894f12aa21ac48888c1139208b42e28834938b0c5c239498397d615024bcd1cd0a8915b6095820c88e711cc20f89830ad215ac2a483150ada19fc4b391cf137a055c4e289791e963abc7b88d0d217a3d9427a86a1087e415c3f7854517d7254c41a49c59e723a447778f1b1c2a3cac677843f0d421e2c24a87ef01ca20d44a9854682af055ca11497992f226f622681032ac525e608185690ada19fc239841f12ce1ddc18a8837021225e22b6c5490ad615a44c18473062a15b435f86850d0626f45f5810302121ddc4e289791ee12fae08194d096eb1d9464749bd883e15a42b58f371e4631cc4de83d30e8e2fac5eb87bf281604b41b09262937b15a418a8e151e3615ac77789831d221184081810b089a35d467787971e72) (ReplayFast.packedGroup 6 0x12a488595b7125a21f4129900703860232129c0a70116436c27090eb22164dac408909883e31c5c99840b78116436c05384d721e9029e04590db016e57ec0f88fe900f601bc05342238e060cfc16f41f1abf602dc04590db03e2408c038807f014f3e7c86384b5014e43d20f8c08b21b607c40858f9e83e3088c0b280b701b6021404181f12bb1088eafd81f1216602dc0408073218e3e7c25a90f521d61c2c39794ec83e307ecafc81f11f3e12bc01a84bb21ea431c8758223016e007c007812920f6417414f80b700fe408c00f800f025241ec4c7904300061c944c942238e5a531a0f8c08b0216436a05bc0b721e905d638a960c82df168c3ed40b78116436c0858f9f2946431c0fd9043059612d4053d2c521d5022e0458fc7020a029c05b95ad21e902de3d38fe91f3e016c05b905d0066029c8638537096605bc84c817529fa546c14f893920f643d443e872f29561c2ca76808d204606dc87541758e3e1c9c391910720f6444418391e482df3e7c86384b30f4e3fa429b80b720ba00cc0fd82a329fa1c7c393910720f60c1c64f8d2301ba05ba094c1fd03fe098c040802a814f022c7e381051f3e43d405381292131029e3d38fe92166029c86384ab00ce02dc82e87050a92194c332852901163f1c0fc81ff0546186c4e19007057a012c06c4129a0861e9c7f480a7218e14dc32d8549016e417432986c70d7235f4517829f294a41ea053c0b720ba42cc382804108c6152432986650a521e9c7f4825901163f1c7b981f103f207fc0828f9f0972016c509808f138621d443b82bd28ea529c46380d912421204137804b0a0613fc20990070b0e0ccc09781310252217c053904302ea0b1c11188e104a61abc48a4a13816e417414f82a320f643d4b0e909893871c140208891aa0a53923d3c08b01fa3f1a05bc08b1f8e152416d80b682e3267417540b7809a19940fc865303fe03644e18528811722447f48e530116285c83d408b94263e7c02f808b11223fa405b82a121ea4264386936b200e05c403d8077218e408c0d491e119ed05c6045936b200e1c345098f9f005e07f40ff94b12166141c82182030376023443a947511020bac061910b057a57c205bc08b04c2284c7cf88911fd215243328653016a14bc0fe81f903fe02dca5890b30a0e297460c802b00a21e9c82140b7805e017c047887329d21e6443a825b0cca194c05a852f03f207ec03d8077218e408c23287272a0e126c0b98171193a300405b885e8117022c87a4a17860a285a045c8911fd2022c3bf907a8117417457990b31ca6284c7cf829f0115394e50996191f3d022e5098f9f00be00bc4488fe903f6023c439879929d257e40fd84c509b6431c87587272a0e394c24d828b06e6408c2dd82e901152bce5098f9f005e22447f484b918ca24b43bf887d20f6017c537c29f011d284e44880ff1fd1224681d8f9f112214ec29b9107218e1ccc03a949509a643d2448d03b1f3e15243328653016a14bc5098075218e29bc8598099112243d2537c507095602647734a13a0763e7c2a486650ca602d429781fd03f207fc50990b30a0e2bccb0f4a13816a10140fe83f303f207fc7e594b114262bcc17380bb14dd587e57b8c6f0056410c02287a78406401a0b7c30700b6519c91e807d218e408c2328537036a023443a887329d21e9c0b7561da94a1cbc32d866101022354a4a9485099e17c2b0dc07d07220a4ab0cc4b30972431caecd0f52b5a42ca865d33104f20d742d9503b810a036c05a8549021933de4d69106977f18bc312849e96db07e40fd8abf18ae302c1218b6c957f2afc66b823d177d2afe124823f16f128be0fd9043218e408c110853719ed287e00780f8942f07fc0fd807901f1232e0fc81fb1aaa307c11f8ca08ac7232c55f85070ac5284683b82f121f5281e7ee89dd8a7614dc86549d583fa07fc0fd82cb013a027c127802a939f3f547d7903b208a40bc05285350e3e019caec424f83f207ec4ea8a07139e093c50f49d593aa277411e8a2e93ab09244ea49eb83f6284450b824913d548f6040923c9fbb199432d86530cc23f847f585351fb955fe0fe81f92afd585e32d86530d8d474625991d0936726cc09b4251896a0942b0ac1b70b821d2a561d0af1586430ab00c6e10dc600aa85bc71100921364b0050a78dde1b842b38774958712b48734abfa14e14d485b4007a07a3ebc81d9045206e14d42838006942f28440fd8abf14662b0c56482412c2928460fc81fb142227fc5108a171416091cb0ac54d207956763a7959c9f9707f40ff846b009200aa7ddc4ab215d3ede4f68a21047a2912465c8cb1f7525660fe81ff1f6652c47db4007895600ec2af886512b2001c44080c0919714d47e5426b919609aa093d47510be049c23e51eda3da0232b09d45d0be1583626a960c9f6f00bc01a8fb69f6700cc0178fb2ac2312a4257935f21851f3e02887ceac1f1ca43c840df80c2037ab04c7112c1158362d18488aba3019cae8560b80a654fab04c521012525760fe81f90ca619840ad895d02b1581e388960096cf08845b3560583fa07ec2ee819aac071c4426a96018a421232afec061054657f2affc2a12bfb073404846d183fa07fc36845838b0609b2afdc1fb2bf30b2c82155f7814a0302afac203207d57ce2ed83a092cf1a24215896691931cec04088c8abe3)) (q (ReplayFast.packedGroup 6 0x231c96281fb099a40fc04082470595231e3578109001e02dc7d981030952138426484cd00fa430c81f901f035e21dc87d847f1fc921de39a83072acd1c8e29f847f114206940528b6d1f5d1abe02192c51f3506660cc90948a07140c15182a120a1140e833829f20a5133683b829f20b5131e1fd840107520a8483b873b2ab20204a4f95f30949091e86184af215d0666150907682533e6c151905a808707ec0cc81290596091c13180731f96094c021873b0e45010e021824700e604a40cc81fb0596094c26382631f965684391807307f610044639482898f098c0398fcb29222b0a0f5c18d03d5094e397958e848f04a4263824f0e8e094a094c4c7049e066432d86530252094c27284df09ce1b0c3328653020a027c04c8502825304a403984a90332091c266865b0ca6042c35744cd87f60fcc0218460848f488450b887700e612a412384e309ce18bc5b68a0721ad131e0cc8043098e133484a412988da027409448c78bba57ca43bc073062a02743688296899b4884039865b0ca61c1c39794c10efe1d0c7ec84a909ca134c273908d13ba1b0c84886b5162a0c544ea44c78086131c07f8fd8898f010c84a8199099a01c406d90670cca10140fc83fb0ca6042c082908d1f6a21dc263830f213e0bc429d8a851b3630d47e580bb0a56383a43bc10b211a07f40ff8313062e567484f82f10a762db45438a85013600aa266c043212a1c1c0cc865b0ca6405c110810b099a25fc26384a90132139c18b86af8d86091a266d08d01b6419c20283fb03f60c3c84f82f10a7632e2263c10502161c1c4bf885d09be539a126c71305ca09da123c1f913aa0934263823f048e2882263ca0b04822b22126c1f903f628cc4ff824d1489066681f81992b8a40ba0ccc04320660a740cc4253a0b60a7483b4043808607640f2865b0cc21334129870709a6584c35b4253899a010c0f2903f21ce094c85781fb013e042c16584b721ad094e129804303b2079432d865303f642dc7e584c70d860b2c07f81fb0c2a407c7f28221148513361298043099a027c04d86d12b1d1336021809f008640fc0f281fb05962b0c85b90c321ce12c486b4253812e010a0ccc24f2055029e178853f193632e2021c0a70332010c20281f907f607ec037807300ea01c47e990152036407c3f69025061e0bc429f8cb9174208f461a4199814e010c332865b0ca6198408282530d5e066480f8395099a17b4941887709c6188c281c52b0952027428187a70eea0c5c4f589d490ef07ec16587238216435c7dd90c2899b010c0538253203e04140fd960521ce133405082cb0216012486b84b7215d13367e190e70cca07e432d865303f61334263852b0d86435c85785070d6a31c4676823d17a906660fe81fb0332407a357c1fd03f6066c80f45558a7e5742129c7070e8e1d0404e86d0814f010c0fe81fb202601c40cd8199072a029c81f424f808e02da053c7470cb6198426984e70bd9010e12780a70dca1b742aa810b001e010c022804903f6585c04e82cb0e8603fc1299495158515561278043014e1d3c024810b0cca194c2958faf206e40f4b0b8507208a1e84199cf3110823ce2053c24f014e199402486530086042c295858684b31c1c3ba42538cca194c29581fb059609640d382530e8e0cca129c1a703f207ec7df82531fc10cce0fd8fe504422df42aa8b7685bf1c1c95f42599fee3ffc2558ffb20061c1c3a240a7849e010c02280490cca196c329810b013a03fc18b852b05be1b6c3b886c70e8e0f6c1ec89670c76096439b80a684b305941fd8401074e1cec12c42df849e011402383f308020b7c387951485bf0fcc20087712a2a005400b87c907b5093e3328653021603fc16f80a1020a1b4428186af0e4614ac3d3877506261d040ff81fd01421b4433286530e4614ac14b88770056196c19984d1049d0cce36882970ca60284254865b2ace0ccc36389d490ef12a432d865308da559c1998b6d13d63f7436189dd09ce435a3d3c1fd03fe5802391c65b0ca6137c26e8fcb049f1b0c127903e8d5f07ec18a83172b66161ca738fcb098e559c86b903f1fca08844ee8a3a8b0f0fcc32987770eea1c3c416450383fa07fc37786f100550cce4e7903c85bf01d407f810b01321d1c16f81fb21ae40fc1658fe50442430c29b84ab16f242bcabf94e285bf196c32981fb0d86435c81f8fe50442439c0d986b516f9096632d81650cc217dc0fd90d721863f9481f91030a6e261a129c20316cd029e33086530b62196c0b285ef200642bc86180a721cd02de16e8eec814f17042c581ad17cd022e053808b21b602dc7cf84e521e902de053808b21b6096405b90b3014e12a4129887528ea21cca7482df218e021487584ef2b6e209c88595bb2221094e16f90c700c202dc859825320ba010405384a90116436c04690f5258a0ccc87544ffaa06415216fc0a701160b7c86d43338392410a129c0a70116436c12990c705bf132c87a4253814e022c86d825321d6096627090f484a7094c0238f9f00c20144803802d014e12a40e1808d04a6029c0238493016e17e4277870d1f3e21cca7488270f1e4442129c253266a029c87a808b21b613848758253016e198432985b10e1a0fcc13c835f2132202c88887af28ee1f52129c08b21b6029c87a84e51f3e132c8638061016e42cc01a84e121d6) (q (ReplayFast.packedGroup 6 0xf841c246b38d3615bcaf085ca8c6704749ae461ba8ea529c43d45ad80a616b2251c4df094517c602087050901171e038811b03a6067a24ec6330d9e46aa1becf9b06fa1fb4045437d86fa1cacad9808a880301dc07c437d893a3e8c2f88f8f06fa14d40818f9286fb186c2f8804303f207fc0fd837d00ee03e418a8f811a9e306c11f8c9e86fb3ea47c28f8f0cb60fec20086611efa0e9c2fb837d0b8e3a5a24ecfa30be23e3c30d8f850e4e01b40458707008610141fd8f77061e0bc44c2853f0a1212a446d8937093a1cfc3958fa90fca388a30dd5c5011517c604585f109960b7a2f8c08b1f2617c430d8f770a761fb47d1461b9f26010c32d865303fe07ec03d80f929420c542678f810d86232c35a8f968be33e4c04587070086196c32992bf099e3e5c36086b31af90e6e38280410735161e036898482271c9c03687990225158e020870529c9140e0fe81ff14a6295401544c7803e547a1cdd4eb28ca53921acc4d72c0d0a66382861a849b14dca7e41998a42523a094c04d0499010e04580070252010cae295a703320a641ac880721090d6614f880720c90a66839829f20b1066638382dd016e096402695b30dca1dd4a7385670e8d010e38395c3008606647be8f85000e3e5c383865b07f61004330878f0be20e9c7d4837d0b863a943f68fa31d4e1e0474b419980863e140cc829906b20bfe02880b68533001c38381fd0cb619840fd878f03aa0a644ae800f03360bfc2f6429980861c1c14c419980863e14003870703320a663c78fa91f4e010c383878f1f521c947cb865b0cc20a643a387ed1f1e17b425484d71f4601b42df8f932b0e14d47a189391e821e0c46e87e7051d096602a80b68333010c7bc80071f2e194c33085b11f1a162c0218f970e0e196c330878f1f521d043f6872d1f463e3c2f685bf10663d4a094c08b000e010c09481990e2602dc16e8051009a57c4016805504ea0cbc7cd90e720063f0c87f90af0386162c38080e91252227cafa81388333010c7cd80070252010c2668199203e439c12c8081218612d403c8fe520b600cc0db847f10ee43ea12cc0070252010c2668199203e416c01990e7036e017432d866111aa440c2f8825910e6023425484b51352430a12cd4e9104e520c861419983fa196c33081fb00fa0e6c1c889250bda068a094c00721ce204c84a40078086199432984c7000e04a438980b705ba013402a852b04b2066450b8502833306647cd4503898e04a405b804d00860432094c043000e0d6409495c5212904a6021800706b2571409443598a063e0c7c2829d1f11001e1ac800f016e016426380430cca07f41f986530da20af417183170b0e1c1c3a287ed0e8e1d0425484db0dca1cbc2958771105a26040038f931f463e3c7ba8f8d0f4214d4432400791c23ecc4ac87a1000e281c76688431e99001e02c865b0ca601dc36380070ac653848f64563800e1ae42b18f448b0f1b441718359001e02dc26380430b0e1332368c359001e02dc26380430da213f446384cd010201e443b8f9b21f63f9486190d70a7e12cc154893312b61e842af48c78da20d6400780b7098e010c332865b0ca61c1c3a287ed0e8e1d0426d872f0a5603f436389871f26231c7d1498791c2231c4acd07f053e4182470c087053e41ba463ca070f423d143d3c8411e991b461ac800f016e131c02181f903fe03642c384cd0c4f1c1c12c458780f204321acc4c703fa0fcc32981ff0b0e189c05b82dd296257c4463882d0eed09661ac82588c4f161c263804303fe07ec31387470e82136c37286d1118e1dd418982e30d5f03e40864627898e010c2668627052e48f43688043099a285c08686af009e13b2313c4c70086133450b85870626189c37286d10eea033c08646af808618c43574627808613342638a1704c607f40ff862708d600ac027810c8c4f010c2668263098e07f40ff8627005611b427686ae8c4f010c26695a106e652ac189831505d2519c2638a170b0e0fcc329802d118e1dd43bb86ed105a55c435784a909da52142dd86270f4e40fc80f8fef00ba0234439957901ce05e40888fd08f4f3e4c7c08f771f4614ec5b64587898e010c36d86dd0e221c1c38987a7118e161c266c4cd1f35231e3328653019e14aa391c04b02191abe7cd8987207d131e35788c7098e13842b38723099a238436d86dd0b0f0a5c189858691c3231c26384e10d5e1c8c2668043025242542b384d502120fcc329895906260a5c37386e50da223843b84959918e131c27086af0e4613340218129212a098c2b384d5021207f41f9865303fe429c3ba877700561bb4470c0572ae220b2391c4c70ace132427084a9118e1abc081810907e6194c38982dd01261dd43bb86e50e4657c4416472392b2066414b82e9062a40fc39181c71fca430c23f90fa8e47422484f8fd900c21c8a263c8c70d5e040c08488e10e2602dc16e8051258a40fc0fd82cb03fe07f4a58840503f20fec3298661215e3f0c8018fe52c2212bc10190c3098e4254af8956f0b6e43fc508830f0b1e30da470c8c70d5e040c08483f303f210040fd92c5099a40fca3382cb21f623844c385210e225834029836f20b63f0c8018fe52ade43fc101833f218614fc622498783f60b2c26690af2ade12bc86148e1899a098c0fe81ff0056580c2368246918f1abc00780b72c06) (ReplayFast.packedGroup 6 0x4ccc99382a122a94d9e9b39171053e4e3230ac6170c2a2e2a50bc427009e014c50b5491864604f409145b5a91e0d7c2da4af3a8a22bcc2054f7d84c2099c7be46c181a61b027bec6f50dc63df2a41cc99076a33121c0c43d07015206337866d0cd63c9260cd017183128ee00c8a3aa8e3006c0078160a8cb1a7c0b9822ca89f1bcc37087da924b02ec3b18924a88b0f5c23051ef82d6182422191eea88346dc101924ca84f4af479492e4a1ff1104209881921fd50463c1959aa6bb0a6c086535b8ca657040215331935a1ca4a9752bf8c1205ac8f7d0250f1d47b65fc8d0b047a32328f0c31d1131461e42a8ac8a2ff1c5c3eb513f863a14ca84fd09f224944f68c393571051444618e9095887e425217ac27f076a0bd41c0505985260f9c03e81e687c707cc0fa8c0c81af1a3c0a380d6844f0f8c73641cf839e41641134ea788823a9a885cd8d04d2373a883d18726ae20aa87fc783055642f206bc0d7042d1ed639b87b491330aac20988989e67105c4124f3191f60d120afcc692b96057a19ac8e311320cd41624b6796ce3ccc6e887631ed52d9e798875f16cd3cc67988dcea1f710bc20550f58e261dc2875d55102f10e0e1d6838296f318245bc50e7abbe1b2a7c4c7e71f11414637586f10f210e1e21783869d4f1a748284c379d4e30dc71a4ea79d4e38c486dc7811c393a9e3c18ea6931b12d4393898c97832f0442a8bf4a1af1ebc3fb50c782621f0c1a250b78e5a1bda61bce971ed9065e2288196924b551461b8924a16720fc7375023884a54b27bbd023115d1b46af381851eee1b42853c70d04f10f8e73582fb907239ba17bc2fb07c60bda84fc2a323d1426620a867702620832517c43f145d222602a8888a12b05cc34f8383282208a2848c7090fad423642a8b48a11310ac7da8460a10b3e24756507f8fce1fa47b1507b801e056a7f4c42b1fd220c283bc05306cd41ce3528447045141be21587d10d1220c25f4c42917d1419e0e99065a0aa011c1b35061883e3bfe1e6846097d305242618ef6979b2f3430c86131dfd2f365f4860f17993cc63b28f30a0bb20e46e9505b8dda1b943fd5059915222ea82ac367202e09da829c7130ee541463f78834a0871c1c3a0903d8dca1dca81dc193031e00aa81bc7bb10b540ce3d7945b0fa940ae2be8666a04b22ec811c8a903a1407e3df9006a03707e4a25868f15fd130e80b84c306cd405e1b3871706d5405603f819ea00f106c16395391049400e1558fd09fff20fc6854ffb907e374a7fbc12518d13e3634f86011f193fbe33c875f10493fa61b4871316d923fe35088fe9397272c41a4a85950a102a143cc37058d0a16143828529b53f9622695a89f5331c47d44fdd8cee3f727f0c50512410be6222878305f13f7609686130b313f66226942a832f1aac0cb823a9fa710f42228eac9fa31e145614fcb8fd215bc2ff81730b993f1ea6580909eef3ddc1d04fc3888611146854fbf9f0a0d6c1d04fbb8cbe19442d84f539ea64b92638c84318e1231e3f4856f0d3e231a7d7c6771f5d3ed663483612ba53ece33b84111f5f04b41064fa99dbe3b6a148c18905213b7e41f8ede9f4f04b4aea4fa38dd21bbc3c84793876a0f2c5dc47358e6a1e4a7cfc2dd06d13e5e00c82929f271cacae687f69f1f1074a204f8d8ade231a7c4c7e51d453e16190839c9f0708dc03b942a9efb1f541b44f79932a1d9a7bbc73900f20a5a7bac8391c69394e7298d8c9ee73dcc15182a125753dce89f829d22793d4e96b82a122953c1e9bb95d49d4f1e2c7a24e978f0a3d22729c8391b2136f6038819e9b3720fc7b74cf780e65682676c6012889338e35294d6993f003c1494c9dab8e5204149807d0be5326e0b687ef070907ae1e781ea98e321547b6451387f20b9a09cc1dd046d04d623a8512800b04e4002813498cb099c5794c458a1a4e7a0c1c64b26b505f60c1817c986f239c4584c1b80fa0a5a60cc7d506d52f9ea38876691d723ac4554bdd8282054c0154b7982da07425bbc13d00552db61b4836b00a209da5a2cb4516921bda5b3c7611b792bce191802a958719042219574950f26dc4124a8589ee13e41324a55809a0d1a529c6df0db61fea50bca1706dd23364ca88cc948b509c22d434b884e0d2c8f74a43809e124251dc021033d0f9e039829285eb0f9c17a48d58d162352519c04d17b9055e2148156945f05cc34f8228942f0ffc1734a1386a20b9a508c429284521962558864893b1c9c24e4a0b80be57fa503c4b52bf927ae341944e9143019c450422580ca08924eec24b2bd915b620a856c93ab12cc8f04039807231924e7c04119c526ce01f8f06934f047c4d3411983ee046244ac1f711290c7e12f831e912f097c44b49a988322492490c04112411426036850893271c5caf8498f897656da175c03f05d51b5e03886d6930f106ca9d442d885a45fa0abc68b02ad129e2ef84a692fb01ac4be4985889a558a10cc42304310b9638982e48c670d5431945ad8e2a16b24c0c42506ad257604089a892b30154a804933889a577a492c67b2bdd238633d891f2bdd2376354862b0d892356a1195290156050a465c675025a107410648c7a9aa08a243dc0a5006e26ca3c7c69f02d608a2392c4f50ce61922368c18508a20e72367d42b05951b063479528870f1dbc0b142e5809a0b9413d4385870e)))) (q (q (ReplayFast.packedGroup 6 0xb6ca75850d1f892e1e0bd90e8933335a46b087c51a61040638b8100910b138c43d95d88e6b207c183873490f7011c271955e8f6b01448ef455582f637a48bf91a082f71c340bd84e102021d0439585550f6a201c88f47b582f6138438681010e8220342aac72b21e62004877452f854256aa080c81d10364cd408045299ad6359c3c18d2082f7040c0bd42bb85761e143c58f1685773bf43c18ef882f71c344bf80650cb20ff436794c702120aec38d90471fae3ec481880a505e21552080cfbb0fa901963ab8064818f198c328905314aa14c2061c6630ca214ac094852880cb031c03284a92bde3e7486282091112523c2eb84b509660af419784fd0b0243a486c817b0b4a3f148029601000b410410181bb0186001444f8884818f0ff4063806f0cb201c411d807300ca12a420384030cbe042c297878d02021c34a2e897f074e17dc18787b509563f8c838901d014e43823dac40707fa0c3c32c823b20d63f6c80c80a721711e36204948e8a5f0194297870d218914be032824f2192031c039906d00de3f7c08590bf008e12a4331865104ee0af416d852f1f7a523c28580a52152431401d945d12fe030486990cd10fe0bc43cf874d13321e32063c04700ca12a405080c708d61b843748279021612a41fa8403215a21eca1a90c5020342c425590d8818f12a402380a1080e198c1fa8403170e0404063956d0f6a2222063c663080e12a40238b8702020084050806507ea100c13090ad0bb20794a3e80c7098609caa3ec663080e51f45c34101820e04040594b87808e12a4201865f04c200ac5c39558aadb12a4032874721d2436425890c4aab3019425486630ca2093c08581050a5e523c856d0ad2ab2430425590d4aab312dc25690bea15b42a485584b121592e1eaaf85d902451ed6ab5887a8813198c32882592b6e14ba032d0b700ca42c432c846d04c2194440f866308121c643da910511122e1c874955910064402aacc35f2343202484b4b87a16e019485887190952098432c846d0ca2207c33184090f6a175c2d1910116ef2004882487b8bb207941b54065a16e12a45c38f9d00ea468485b8b871f3a12a403a804708da101c33184030cbe0984a76827704f241e403290d9096e43a4aaf85d9024600ac063947c80cb096c19780a1034a118c20386630806197c08081071fce3f14059806500562ddc0878123200a21ecaaf858b21d142de130870d216d2e1e25d84b921b243a45c3960d220a45fc6f4c80122012e1e25484a1100b425c40e865907fa206c2019021036a556483c839d05420de45c38d491bd2441440287e52202350c38b956d0fa937a640e87371bd15566aac95f312b95766aec9040ac2f13cca4a54ed903e207423694ecaa0b175c2d29504ac2753e424b42e586ca0b92b08c81d0e721fd299dc0512675583640e87370bb61fd23cdc81f0f3545fe40e881b22fd52ce03b94b2a2ff0d7c8bf56078122071c820558b903a1fd43fb85bb06e6562ab02c80921a5562eac59518a16f207c40e846d216d179e2f39596ac07207440d87d4ac0300bc0188facabff38343c08e08abfb1434a755053903e206c16e90529bd3176c3ff4ab79bd21f946f84aab956e1f9455555fb8bba21e2afcc7170fa91e6e399879aabeb1b6c3fa55f1903e2074130846b0e321bda23dc6fb0b12141423d55efa18a42c42578f9cabdb109441655e38dbe15faaf0c23505951d563aa86669397108c10a42758e1a0b7413a47678f3e1d3416087668e47011439148bf8d4a1114320878b117e272aaefc12d1eee3eba801c0e52005576611b82caaba31aa42268236ab9b05a4a6b83ad2049571e01a86fd090109c601e870304e1127614e849c8b7301c402285b8ab83529c18055bb86e6541a2afc5370abd29be0198a6eab6f0b6c1044a5585b62952a8cc7272a31569e69e88471a914b3e95e92cf053e4502885d10b1cd5455e14e9156ab2b2f5c5cc80bb16e1561e0398296a0f7006c83d4d1b8ec6346a105c20b28de1aea3c6c71d0f1955fe1348086aaf31cb424f511981ca44627e8c0e51fa155d620a820caacf01e4a60553b888e08b22e7c7e50b9d427e84f91f49f971a7c7e54a078066281aa80c2432a01519621f9464aa73108ca9648dd8cfe2372a97c7092b85277620a89dc824f118c09353f38d42578a85ec43d217924663418918939b11044e649ff85d24fca2e2c4470b891ec603b87b093b301fcaca49d393a627fc12589d893a7090412289d2aa3f0da498f8366841f1064107551b8032003c06c544384c6510a3dbc13d0f6d1a5e34b86990d2a341aa8ac715092154162d1836aaa0310e43c754fd88aa102aa76c73b0ded539e1b294d49487149c52154e5853e4e2250bca170915536ea559170a9ab10ac418459f8d2220c22bcd25f0406470a191c57906450c96192859ea9972f74a1154aba79e12bc9f247b78afa1edaa50d48f0912533438a836ca9071c243868368a71b1fa49564a1780aa285a626c7e71899238620c88e08fa716c42d987d309194df624680150ded48d6067802a86470c8c91a519b8886347a3dbc323233516d61ae85b48b3f1f2c3db459b8b3e166a993c9610b21311662293ac992f1c442444a438e22290a5bbc04516ee02821d9d483078e0ecc64b415582aa08a28acd32726fa0a741519158a6fb4df414f9160a64f) (ReplayFast.packedGroup 6 0xe4c85c853502f50e4e858870d001642ac061881f103a098439486f707263ee42858b0487272954858417ba1621c3400590ab018605ec78d435d8dee0a3e5908837164d0406080828f1f7204a449a90b4851f04041478ff9266a42ec028800b2156030c40d80b7216a142c2aa428f82020fd43288125051e42d40948fb9043a206c1c9883706ba308a1c9cc2506bb080c81c428f820242c400581010e1a42ac061828f02f7142c5198fb88203002c061846500ca207c40e881b04c205ec01f81010dfa0d7438683930a0a35dc52e8a5b1af253ac37b89230e361ca43958d750f3e1d6c88e87e110b50e4e1ae870d02021bf40bd803f024a002c06180650726580c2c08fbb090245fc491892d211e53a443e849b1f2a011c273955f28ba40744be90e4893701845c34393824a194440d865f0b6e438c2c787c51b0a1d7c6c1435d820205ec092800b0186194432f835d0e2e16dc86c91010a0a163c6b7435d82021bf40bd803f0016030c2328065103e207440d826121b214146bb8a5d14b635e4a758d750eb61bdc491879f0e361e6487e885b2a1e1cc483c91050fd6541a080c00b0186207c40d810121ea4372080c35d020205ec092835d1f76002c061849300ca126c442858f1ac213a4271878886bb05ec00580c306ba0e4c24d84e30f1243da271c81f103643d224dc5071ade163c886849b0fda44021c9c81d103657e21aec17b024a002c06180650ca2197c2db835d0c3e18746ae8d650a9a357a1aec06506ba0e4c2718d630c52361c2a68d7a89c71f946b586291b2215346c043939af21f946b8435d8e2e207c40d835d05ba1de21aed0f7180e000a0bdc00b01860194328865f02f64cd41ae85810b5e1c4c271803b0a0e357452e8d7908fa187c4918d710f321f941c985c7103e207440d82610e1a1bdc395877100050e4e99a85c726d60e4a2e3d1052c221b2cadd907889c71c4c0bd93350cbe19441ae85af0016030c40d84e30a0a3482271c5c709c5221688681291f9d171e2c0933500a2124c9b590a702a20e4c46c85c7110a04a4380910c91b34dac38680650cb20ff4201865f09ce46b46b585d9171651742fb806f0742358c11d8d3f135e1fbc813488580ca171c0948fa100c200d446c4393903614146bb882307251c4e0bd93350016438c061871321ba22147e08935820a24d2442c81b0a1a15564118d7686bb05ec99a800b0926019440d835d21c622142aa84ed1331155699a90e326d615524cccd610f7e35a249ac00b0186124c032881b14660b6c38684ed1ad235743b28d14910b0d740058885020a3f02442c35d0016030c0bd871321ba4cd4871881b0a1a1f166bb87bf1add1ef601d95fc8e274cd487187130f6a1556407908e86bb05ec028835d0a0a141c2aa80b70f131c345198fc88b8f1c3440f881b0ee23f222aac5070a0a138e7e2812921ed129e2b791a92ba9126e88b85351ad90e4e8518a5d103e20741fe840304c21c3437b872f0e560e7c841911f06f635021aec00b01860a3e40d8d2082f7002c061900106ba0a3c0bd8d6f103635dc8bf94f4851f002c800835d01860194328865f0b6e3eec147900486bb1414283900902523eb2147cd5d1af2187c6b88c070fca40420bdc00b018640040bd881d10361f5400590010926019440f881d07ea206c2018261201e0dac4cc8279002e011c02686f71ef613b47d691d10e5240320bdc3f50ca2206c201865f0e261c5c80b9009201e16dc2828d6f1aee1f14699400b82f642c400585f90926042c27780650ca2206c32f81010b5e44041bf88110b12200c72a9097220a0d741479004867b0dcc2dd85c682f3019432c83fd1109002e2aa817b220a43a485884a70726019440e865907fa100c19e86db0e261fd43fb90f70b76177c1b99021073a002c7ce84e32bb1002e005873521f9002e84b81b5006a01ac380846500ca1c7c3a6849b126224d449b94752aa212040bc800b0f7a1b6219ec55502f644141c990e92162129c40f8663103a1944130833d0f121ce437b84c720a628cca3390f70a623f1487e879d0a1a2c123c4d09700ca41e43c48d3182163e723c4c06d006a0a84ac5873121fa161c7f3878910e6581a3c4c79929d20454a83951920420dcc2dd81d729650cf684b90b10f72207c40e83f50ca2100c32f826106d616dc8028279067a163c00b80471a6a1bdc7ce8739054241e2253c3930aaa05ec032881d07fa206c20190b121d2425c88091050e2e4cd480287d5007e160482990f70dfa120449194e91a62129c83c82a12a323e742dd8788894f206c38b881d0faa019440f82610e72584425386f70c42187c0e089e29a6305ec880881b0e2e414c87b90b10cc619445198fc50a621434690cd79106e35da5c3c1c1012121ee424883f1b2d1e26365887b0739129e99a871700ca207c40e881b04c2042c7d58f7b094e1ce43ea96111efe1bdc30f86210356278a1c9c17b22fe44042aa817b220a2e1c8bf817b00ca0a3c6909004851f42c4380839320f201b4393825b08ca194440d865f024a163c17585b712461e64a748d312a3253bc39885bb21fa1b2c1b9828f0f161e2481b8f5c8727207439c83930fed34c640e87f50fee16ec1c9951920f134860bd8065103a1ed41ae81e3134a1be436d871307ae1fd41c985bb021642c47ce90f720f200d4a8c893128ea)) (q (ReplayFast.packedGroup 6 0x197c03287b50b66175c9a584d909ae13f4291832f200a44048748f9d1f8a1634018800480cb05e400580650332175a032c179001601940ccc4d704b101960bc8259001622241fa840306d605441048199021605e4af8871b00ca42dc394872b0e5e0d747c5908b2136424c85090a520d211943a6882704b624c485186fb0f5226421aec40307fa1cac397839f06f6126c1ae8d3f171614a41d883111a950dee32c865f0bda3e1c7d58f911f320dec2df8e8686bb1cbc39582a120ea202c8434259a202425c40890e882f3002c44483f5080605e412c84d52a09096612c817b21b105e60bc82598016136c962878c82f3002c44482092b6e1c643da817b065e0af486c90051f8a13540bc8037291e175c7ce84fd0b0200120bdc17b06ba002c20384df04b1101e2a4878d0015096612c90f682f7101c1ae817a880f0d7400595f12b6e09647d08fc9080e426c204910923a20a8487b872f20f9102639490f6880f0d7400582590a9210249a5878d080e136c87b435d80161524204934b0f1a196432887d90f460d7224dc7290e564474876880b214111ee3da888e880f002c38c80550ca2197c86543938cb21944363435d9036040606180c79ee221047b540c390963b72005c06504c2031c2a480c30202021400590b70c3e0d7491e873b010253b437c871728ce0c14ab7948509e6176c858910121fa3f9c8828463006a1414a75874d0e3a14ec3d494a915e21b621aec61f001642dc0808085018e1524061806504c242c483c80350dfa141412d805f29d6248c496887d011e0a8484b917f2202101c87e83930e420d72203c46d103e207439994570ded0e4e7f39079080e0ff487e830f05e214ec707435da1621bf4231854900f60d7487e874d10b61ea488287372c1a585a1aec3090f35002e00590c50202002c8548035018e1524061806504c21c341c990c90dfa1414a758927132a11ec15e847d06ba433223ec79f177911ee00590a9018e0e4c8648505020200d403286fd29d6248c3cc870d08c6207c40e82611e520d1c00b86f70e561cbc26390d320da433c297835f21150d7640f881d0e521bdc40d835c8203040400590b71f221b5415e90a90e1a031c2a480c300ca207c13084e3146643247de86fd0a0a1ef4493899508f61e7c2e3447b903e20745de90cd0e522c1437b4101801604048624393818e15241c941018202031c2a4847c820311b406385490186019440f881d0ca2197c13081011f3a42c487e85050e661bdc38b910108f643a42d7858921d2152432c865120821b0c35a8f2088f719641fe84d10a021b3c82041019f3a011c063879f0e9a019485886fd0a0a040413b8a33057a126c7e2410180ea1b6c38b93612202031c85885050dfa118c3a6854901860194328865f21d216bc2c4847b15f2248c080885b0e421c744089079220a4cbc84b41018b12206c3dd8f24818f002c08080c71a6242dc0858f90818f040430f800b00ca207c40e86511036197c13087132152431423186fd0e1a031c9b5917f1ffa16dc86782eb0b1e248c26385550ded131e38d87290e561cbc86690d320da1d343d4825b10b5031e386800b21161c7c86080c70e56202c86940c78016422c386861f103e207413086f7098e1c3400590a9018e28cc52e850d1f79131e130881d103e1c3437b8017068e00a401284c700160a84836831328851c7e270945d2c091c4e08090b721621cc43899097054241e439d871f216e48f41828fe700b60984a7687172202425c01a8065039a5632389c101216e45fc8808713216e019432c83fd09921284aec4731a16e42c4080861f0e6245fc88087352c1a2dda39ad1012162194440d865f21d216bc2c488231b091cc601a86fd216e019484b873120f2017c39a90e914160c3443a910128ea1c5c99a87bd136628cc8c54735a16e01941fe8403099220146b585dd1136358c4ec91050fde34fa398d0b7212e0194130923d0e7653b418287171fce440402d830d0e3f43a4264949f10091c4e40690e88c3f002c0bdc17b20a643222e3d60f219905ee85b905321ed040600590bf216e4362005c00b020205ec86c449b97ce1ef20bdc00b0186138c386810102f6002c032881f103a098486e849b21c21c7c3a685c70dee1cac39790e520e2187c52a8fc08c3f096c37e84650f7a248ca74885b0fc654622e3c1010016437424d90e10e9a05ec37e870d0186019400b8347057a28cc7e0850d0f7a2c3c57b89270f023de22aac8231665126e40f960e8203207c080960f093511f6061847c893704040bd800b0186138c87b849b06121e5a24dc73520f21bf40328fe728ae552451989311f8a51d43de43938186138a1aecb0f106e2c2a080c35d001605ec08080c321fa1c3427191090a0a1bf4032881b14663f3401d87bd124e24b4441887d07263e94030808d09363fb43bf9081054242849b5900d0376411a24dc537014a3c6c78e876101810e4e3868a331f9a198c32c86510cbe1b5415e80ff2bee3faa1aec00b02f6030c29a835d072611f627190f686bb14d440f881d10360984386835d0e1a14d4032881f103a206c3978771072641f4a77893128ea28cc7e4803b0a0e11f4a7585810e021f5488643938a0a1e7c78d417b8016030c40f881b21621c340bd8771216905ee858800b2156207c0bd879f2c1e42e20bdc00b2156) (q (ReplayFast.packedGroup 6 0x66e23585db0d1e12cc25591668053009427482470df2002c21285c7051e1ba400f80172b7a112423083cd289e18a4165943501421a3c3c68553107e2c9a012c4e90cbe1a9c12386f90016171c3748029003e009423695bd079a066ca278629286a14a44f18a3715ca05ac93a446d8dd21bcc3fa8fa308da1cec98292fd26361e8429a8b1c804b197c35386f9084a171c37486f308c2112c22487ff0e7600a400f81a30dd2523401280f91f4611b493c92fd2636476c05392da8cbf1b1c123c6f913021d642e3881b09d21af4a2592c5207e13a42b592c50596042c236846b048e0df230fc0d50a550a3e67a86ef0dc226c4a3483150eea260432f810901fa0a3c3898fa308da187c3c0878b151d1f5614f89c28f8b042436347bd8d521eee22882368f3724ac676460d948a5402105c60d0415155607b85548f1b2894525823d13e5197e32f8b5914fa1d8c5854789aba6169c63447798c4a1df4365473b95561f9c3f48b428e67106449244ef8ce213ba294c52926011cc63ac87a48d1f11b423595d68bb711b49f645b7892a150228ac42f28ed13be12586bb28de277224cc12b03a111c633b846f8f86511a1b5d09926ee1652169c2ab01ca2b0a083c10714421bbc37087bb2a6a49ec16942d58a9e1452169d21f0ee9041e5a491870de61b8437486ef168a1cec5a68425062a2a2c1698a9d082a08040f981070052005c58a87950f0a0c5c52f827914ea09a41559063247e42f40ac877d15590b4e52f84ef1656080408386e90052007c00b847113da056c30982d3079a2ab4ad08315151609fc92186350dd2007cad081072446176c22686ab046e12643cd924685a711c44f683cb020e1ba400f82d3155a56843e2924085a7041c7f9846b24923fd420f86e1002e1bcc190844906d60e9460c836720aa0b4c16a846f2312493c2868afe88e3107c374801f07a60c5414b85b7064211247c28471062e419a2dbc01f0dd20c5414b8a8b07a61bcc556827f0fee0ed43c6938089df1cec4b38b4c88e31ba4370801f002e0c5414b83170e8209dc8ac41078e62049463484ef13da1b84379846b08e2041c54e87d7025e1ef2083c1250b6e2844328864b203631a45a6815716561efc34786f30dc21f54214821509de27b40dd86ef01a21ccc3bc810722f916de27789ed024a1b8437985b70c961944348868b0d1e406c5a68b2b025e2a7421487d50f7e1bbc370821501a21ccc3bc93168e63288427789ed024a1cc40958a9d0f121eee39d8b4c820f049427789ed165604bc54e842912ae2bfc37786e118d2085408380d101f61de43998b15169a2cac370846d0de61f543df9211280614dc9f845b7824a13bc4f685b7165604bc3dd45b7824a11c4235868b0b6e1b84379815718d21f5a10ec43104391f1613f831515151ef6595868b0b6d1eee5088a9c8f53107c1b5479b955a1e363f38b52893300a400f839509311e2623584710fa21a242db44ef89de42345644771895e452a3adc31d075e1fa484a4523876a09fc9c044ef8e762d34212852314421b8437484ef024a1d6c54e8131165618b43108ae70e7e1bcc3748b3708da1df455687fb162a1fa424a93ec8eb7005c2df446f88de11ac3b780d528c51cee37986e10dd21bbc4248b448b7f107c1e995a907ee0c5c82a45238dc21ba43778125003e11ac10c842313962cac6349423016a2d34334868f0ee216fc3be8aad01a20c5453a8a5f2b422a2c155827f200e163c9c244ef8a462b9c37486e108da11ac04f874109dd0dae19083cd06d51cd6224839c8e672d343b28a748e632cac09689ec8e3f3dcc967420b849604b4105471b8cb61b12274c4e90dd21b843a045c78d06206c23784710b8d1c5e20182ca8df31c5c37c8b588e2f20fc389c6f916c9187ea0093ef0a6e483a2e3c1fb0c3d13a62e3846d08d61c4c2b584e88e27148c5748abb108e2bba37cc849106e2d7a32fc65f160a1d9453c465f8ebe1d8453645c78d92148c2b58ae902060c5418b8ae1130a2a0c5348a370596400a2c6c44d26c9148e2c685c708da148c32f84ad096e4f7a35ac6850d89197e236846b278612c49e5461f8d52199a2c6c10b0b19176e4e98fb68b8f1634236846b0a464f9408593f709564f3a2c6c46b08da16342e185238952148a2e1d4ab096a12ec9e145c1895a459a2dfc6ef0dd21b843798b4515fe1d7c5a6458d89521ba4370858d0e7e45c22c6c6e10dd212a423685bf095a16322dfc6e10dd212a4235873f22cd163639f916a8aab114ca15452f83c20562294c46d08d64bac25592f48a471ba4370873e89c713943a3438d98e633bc11f8ec687130e341c444d98db61b943ba44c7825e04ac60e449b9a6a304c0968b84890301cc2d0440980c200cc4484407814a2282201c6a90d890ff652185ad04390ec686890e6873f08fc1248b7286f71bf43de417b82f64c1a1aec6050c1e33f212cc25924e2170c97e42598b8216fc93c41998b624fd42d9417ba60212c497a41798cfe1b0a032c0410901002e34195ec800b05e40bd800521aa002caf888890332423c1af90e3100601920ccc80b00cb439439590d8800b002c444800506be019412c874703310966005800511120d7c26b9097102601920ccc813212d0196002800b111205e41af90932be22024879872b21d100160bc800b04120af444487190ca2) (ReplayFast.packedGroup 6 0x48523caca5f0de21bac371801d0dea008c5658b45062a27e434189c50f2a2a3407c8a4716321b1c0728b5b0d4e1e2c59c87f5144129d68178fd505e24112537c85310822d6a536c57f230927e60fd881b13f129ae5658a69907e2b5252fc84310aa2d6a52ec0e50f0a153c9014a5b882219ec106471b8ca61c6a525c56f06d529163548236946f098c13089e29467188c36448c782e6231a512c1650b95207e304881e93df184caef49cb939627bc54c421d8d220872510c7e5242927063c580e51381286641f9262934f269c53d8a770ebe29aa500c56b0fb9269e4d38b550ec62c1a4d3c7650ec22c024ccc9a70f8226624fcc44d084a51424fac1bd225106860d081bf0392072c89641a18342457c0de912e834306840dd924a93e727cc4fa81af037648724fac9f3225e069c89b49f3837e07240d99128937327d44dc89f893df04ac50c49ed8d0247ca4f1d14b25ae0a7c963473584c6099c39a49d38f720d124e5c12d025e280240fc69f02d6207a4dcc83913dd15962b286c8935f07e440d843128a1269e55087c3165d26663df8a9887070c741c149918a9e47fa3e8c7d1233926367bb8f8e803f11343548f832ba226140fd881b084a260423080af003d25f60b983af0fd210fca1d48c78bfe231a464c019001e23224abc495259524d640b867512212496354873a91b3114cab14547892a151a139c2731cfe210c75848c98d5205f4079823484e709cc4508ea911923ed493d90890896574c348842328460d9467a95350e1e351ca34810509b20a543a09158919322847548273084651a493d92630f122462139c423062a37b4a348e911d5e09cc66683171b4e1ddc3b2884b1d52234c758879701fa3a6c3c580e5241d09ce557889b1d5251a474d8e910a9a54e418b88c91a8e369cae5945f1f6a042471f82732afd226e211868511a6226ca1148d5a8563e0c28b48c990963aba450c8411d61226eae887cb13090cd619a8f328fd757543f5878e9123184c1e495de911f16ccb0585ae910b11d428748278d061b1240fc243087220168128228900710ac41647ffa23219021b5c67706d51fee2b586c886d704c41b547f782d63e323f5c96311751f8e25c86ee8fc30e441f347d98cb651423e5c0ab0096005a3e4d42b0f6b0fb4a94458b8d061aa4218942311a6572cab182370156005a032c7050b1601923d8c07b292d1e362968959010d1cee34085690d8d055634c81550d75013e0278a43092214e638a8830802f005c29c4719802e4df237bc0172995185600b8c648a3f005c579451d802e2f7228cc017207505f600b817c8a2f005c46a4195802e065227cc017290d13de00b87c88287005c0a1447d802e1ec223dc017196d0c8e00b952484fb005c28b41f1802e1bda015c0170055051625c8fe0806f00dc32e948f0bae222413e8145287205441af888e828b1c640a295ad25e609f48a28323291e147c28c92f1097a2e2c0f8810d0efe4b42191c1c3039a48a43da92de828b09f4a4784f90bae2224191814529624bd4a4785190a3e11ea191c27d0cae175ca47851902f2199432e8889000a223c1af943925ea23247a993070c2a359430c8b9084fb005ca4784f90bae222402a82610e8e09f4050802b06461edc43c92f484fb01d497a4037a91e13e428c851d0a3e197427e85d704120af444485a30b4a09f49418323296201d403792f123264bdc97d922923a61bec01b80a50182221c4cb847d25f21d1c27b427d8bae523c27c85190a3e222413e92f52bf60c8ca58847b80f6043213ec5d70b461c64ad6945d25f6200497e41f184fa523c27c85190a3e197402a85d711121c6439d847b2b5a451415092df26d607c4447473b84c21e3402c80710e7601d403792f1232649c497a91d306f202944bf89b925f11e3600b80a100560c8c3db88790e8e4bd223dcf5303e211ea39dc07525be533c23d44f789ee523c27c851f0412175c44492830b4a0c8ca58805900ea01bc97a825b09fa0af4232927523ae48b48ca80a5006e04448ee44f7a91e13e42eb888909ee4a0c19194b100e64b5a27bd48f09ee175c44487190e764c7c3da87488e77005c44787cb2a1e4b5a13cc051182d011e023827889ff13fc07447239b3236840728ca68e270124245435b86b60e8414946f98236074c022861a8de707344c645d980e61762377c0392a064cf2374c05f14dd1b8637086e91c561e0471746e98f161e147b346e19e86386c3c18f408d1f0aecaff8e0286ff0dfc8e68e5a8cbf15d430e85ae8bb7107405d94548b8f005c06492348b7f005c0659568898f131c937914103524892263d21b225a069c89a4159802e1c8c01580c502b10ef62638b89077a2e12263c3c3079234ba24dc4c7093515565b98b89047e2da2274c0132aa9005e00b84e910aa2d7a274c843002d03de07b95e6802f005c2748ad88a53258c4a344e9802e20fc567446d8d561552235c9670c690a3e09c952c848f0b44a3b419b879a52da083d2db26360bc48ed402988323eba012c4470f1d007e4d3840a802f005c083885310822d7a00bc0170d061be200bc6e90dc21d047d1865f0d4e00a439d86f90b8e1ba437987f5004a13a4123828f002e18bc3c693ff0f42506200bc65f0d4e00a439d86e90de61fd401282470df2002c2e384e9003e005c165819b014217642df862b289d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e2828fe10f3e224a02ad30500024bbc25c8253060e359c001879f263500c60188746806f4ba403c80550e5e00049778035095e0c1ca63931b0e864b3415487091262570498e4031a5d200c497e84cf10264c2a018c4a900024bbc0189151006a4ba4397849300c200dcab394c118360a548ed92792bb606d4033806f2609019e27081ed0be62e8c5bd80e517bd00de3bf92e90062454403c84a923b6019c01b4079a096413c15192cd00a20d1c853830306a20ac2033c03122a2018425492e900024bbc270930b00ce125c498893928ea21f44c78a07263a4cd496640678a7e0c1c98d4037a3b64544030800125de00d498285372c26023a018c26300e60114a6082e9006216e408d84a909ca134c01580f1260a4bf405191db00ce00da018c07329820ba43978cf7089e01141319279234a0e84193802b014600c425484e509a64c1497e806b006e00f63bf91da806f14dcae78496806301cca60904b14f24b342ec930b00024bbc1898055092612b42f98d631cae09a46db400180624c4c0bb930b0002454407f8080806703fc8ed4001a62600dc93c800125fa01fca57400180624c4c01992cd26d64ba48258053006e49e44d792db0542017c12d811b02ee4c2c0e68261024a4124827904d08ca12d401e91db00ee1f2c00b9199014602c401780011f8e1bcc3a5887510e616ec2de88810f32541c1b9837706ea068c44a82310b3a4d2c27e80bf0182106415583ea807b00cc9669313209600c4029803724f226bc96d872702ee4c2c25a936b25d20a842c3931b0e522954aa39199260a00bc01e403780624c4c0bb930b00664b349b592e92096059408892fd04a24b6c13c8079006d0446018931302ee00cc966936b26164ba4262931f00f7204498e4033a62600ccad692fc806700cc018931302ee4c2c25a8111053e0a8c96d92e90efe1cbca5291db2a8e49e498281b700f604da088c031262605dc98584b500c2124c019826d25b6093493c8259036e024443994e9092e1dfc8ed853702224c12126c26d25b600c49898177261612d401994a500fa4ba40e6824d263a4c7c26b93050efe04dc8ed426d80624c4c0bb930b096a014c136930526560d648cc80030dfe0b04204426d80664c4c393803d04da476a126c7030066281c19d82a326e508be3e59198806300c498942238212466202ad56f25f900c602a8030807b12cc1264031807a4c2c01891510103042c8ed84a325fa1c2c26f897f26364c1425881052332101c588810680634c2c01e92310062070c04091db0e16088c99584d712fe56b48cc931b25fa12d48f34223a3b64c1425e833d026f016c046887329d2552423f92db2b0a4c6a040d2312616070c018803d23b6016c040927900fe01f497e92db096a0444982892f2a910446385932b09ae25fc8cc91e726350206918930b038600c401e808502ca07a4042930b006e4b3403d92db01060a7c39684c51716551c25e930480f7476c02d872f0102551c97e8259260a12d4037c5372c26023201bc00f010a295401b80830e5e551c086403794aa02dc249872d098a4864aa385d7006e52e201ed231007a01dc037807b00f249e48a892fd25b606a4088803104464b3409b930b151a12d416f94f92a3104de00790a7065e0d1c15e80b70006136cac085d7291e116498e858109fa4c6c37d879d026e2ef44ca889c807b00f4985805589b61d1a01ed04f209600f496694af25fa2a0c96d8055246203fc8a88031038612d405b8a55068e429c0019199057a0b6416682df10ea21cc44094e92a320964280930513aa142c98d80c10612028c07c822f0a3d140626b874685bf017c046403da46200f43bf92da807b03fc8a8829f007a4bf4262850111164c6c98280fd23321f4416f8002807b00f41368103260909b607f9151053e12cc07e86e92472466443a931b294e0c24ace826d0005088e07f9151053e00cc385800f00ee01ec93c92fd2c2a4c2c26d81772b02123c918931d0b0206a40888222867b52bc97e406d8e4e01b437c88d712620a3419e95188abf14147f089270efe256c2af91da951b01dc03d82589517003ca4b459f8862167a3dac2350466192c3da45e7806a179a176c03509760bb2186c4bb06192336009800f033d1f4628586ff04da23343b345559092355a1cfc5550fa230041cf8c988fa308f41218c148b9f1a742e746218c421f42463c43f118d176e33d85da84f3001413c4471826211c22e0c4b50b812a0e0029324935f0014943458b935e162a53ec2491f65066e224819a8cbf19fc32f45d989ce176219fc1d5267509c619f827094f71a94a9d4a79800a4642139c273189d011e3868046850b096c14242f5887a0bd2093c03f024d29de30293f29233109448c49cd8d3a27322e2c1f50b89285e64b8a168def10a437b4a6f887a5042534c3b716f10d2e002834a91ff111447f429985460a6252cc85310823652527c4392335291e31292629443206c87d49f98ad618bca934795928a0b52021c56b0c5e1b22011ca6f0f2a297c021802314d227e441f8a4e808720fc5a740238086297c37886e300461a9c39d8a6913020c5c3ba40438d06297c37886e30cb60fcc39d94770eea1d64021831714b1008e37a86eb0fea414452f821f10360074011883f15aa2c8c59f8425062a514407c8a9108921e140728ab30fd2) (ReplayFast.packedGroup 6 0xdc8a8800906164c2a004c00924624dac0204009806e454401e80090e524c6c01b915115be4bf43ab803125b60004977853529de24c4a3a80590ff1002601b915115be4bf4023832f0daa0af43ab803125b6000497794c709ca4c1402a936b299e48c498e803f05d6248c493892929d2220c44f95192a92476c07d91990a0e030400486090435015640992e880834ba499a807a807b138c982403780024bbc01b84bb09724c2c9629304806f00c496d800125de010401e803724620154a1492cc80ab017c382829f09fd00de01e8041006e4ba401892db26d64b3419c800125de4c744c7892d10fa1ba201ec041006e4ba401892db00be0004977803d00060154033936b0dc61c24966931d053e16244c782ed139e248c0db82c10f3249e48cc87cb00b9019e98d803d00061d3400092ef0dfa00c496d8721008200dc974805f006a096c2319049209a01549b592cd053e019c98e8589131e0bb44e78923125a06dc3cc885b10ce0a2c14687ad04de0bbc44c89050705019e01892db006e4ba402a936b259a0a7c01e800300024bbc37e805f00ce1b9c3a0406786c242443ed85810b56179c0d295af07b5015601892db00820004977803d00061bf491880e900be00d40e1899c807b010401b92e900624b6c02f800125de00d401e829f259a4dac13a923106be070c0b8931c807b010401b92e900624b6c02f800125de00f4966936b246213fc380931d06be09d201ec03125b64c6c01e930502124664112810323b500f601892db00be000497780350dde4c8401e404180624b6c02f800125de00d49858055259a0a7c96293050dde4664020930b00624b6c02a92cd258a4c1414f800125de1ca43f689ad00061d1c36e8145099e248c08992fc80ab4c2c386874525fa1c3401892db00be00049778a55258a466498289ad263614d43d08864807b466407e91da806f00c496d805f00024bbc01a9049209a0a8401e92cd006e015446b88db28ea558449b8a0b01224c2c0d281c1036a48c493c811b0fe202a497e931d2a3253bc380869b29d6565c27a86730b0a1e6a02ac03125b60a8402f800125de00d4467803d259a0004977803500aa4bf403392790fe201fc98594a3131e4c1498e806b0dfa000c13a836524621fe452a8507233101ae00092ef29d626cc28285072462000c172919880cf00f4966803125b60a8402f800125de0de48d582890e420ba498d959d00060dec52a919880ab00c496d82a100be0004977803529f600c496d82a12a0e0dd428482e9022a00f4966951929de0154001959d26361e2c3c28d9480ab1a6c02f800125de00d412d9049209a1bf4ae394eb0ade19cc27a805512f621d4a368a0b0b99015627a869b24f2098400092ef08c64124826856f08f219cc4bd946d0b9a26cc918806700a2217c05180e1002e476a01ec03125b60a8402f800125de00d4824904d0e0a00dc01e887510e651d4a53879929d224842f8856304de0c0433982bd06620cdc02a930500d6222c97e85092a0e5464a7782ab06ee15bc34d84f5269901ae98e8709057a0004977892109fa1e64018805d0126000c1bd822280cf15cc08c872480bb4b6c98d810701d5015600092ef124213f401892db00be00d437781452332000c42e804181fa4c6c99091da807b00c496d805f00024bbc01b82a1121d00de00092ef095212bc97e872d286a203c98e4031807a00c4918800125de00dc8a89305097201549748299259a010401f877f14aa476c8cc805b014a141c046887528ea2204a7580bf0da6049a02ac03722a2529493c805d00024bbc25c8041006248c401f808d10ea51d41758080808300dc8a88031246207040d492e9294a49e201bc00125de00c4918803f0e5e412c53c8073259a5304174810523321dfc8ed80a5006e4c1428392212636010406082c10006094c25484d3080e4bf2020c5070e0a221c4418997124e1d9c01c80030952094a01bc4e52b1e000c160800125de143401f95f7110e2344a1a8271263900c639782630002412c82780310b7600dc02091510bb201cc67b80450d6e4c2ca60844f04b2046c0e986d7072e00ac23e942b056e19543258657081602cc10981592afa5362020c037260a000497780350972010493c805d00aa4b349b5933525d24c740da8701011a21d4a3a94eb00b3141428380030252466202ac00125de00dc98284b90efe476c033923d25fa571400187a30abd010601885bb0e5e01f4020948525f90106825807d04f24b34a5292e90e5e306c03c811b00024bbc01b9305097200d4042849300c21f8c8cc804b00aa023c275887503ae186a01bc0310e5e0004977804122a200dc27084cb26164bf412c8061294a306c9748079061a52f498e4037806e4b1498540378082454400092ef006216ec4ae92fd095e1cbcac7800304c6412c12c94a500fa306c9748279006e01e40e692cd23b6160c1174041806216ec2ec84e50d6e4c2c2dc8258806300c401ed2c52a5e4c2c406931c80630004977803126d64b34982803d2ace530491e91db00b201cc97e853722a212bc24b893128ea0514037403da60a0004977803126d64b3402094a524f200f48a885d909024c2c25484d325fa01ac3bf91db0a6e125c49894750bea0206a97931c807b00c49b592cd007a4c14033c00125de12e4183931b0a76019c037d5c50005)) (q (ReplayFast.packedGroup 6 0xbae231846908ca24fc4b18593024a04bc0dd8a1109822a5a10dc37304350b0628785290b2106562b58a32806306540188843109a2d8a146c1f3122106560188195051a210c528428d8d0615ac5d8422f8f860daa10dc6cb0fde0002018c0310bf21fea018c22f00621aa410d856b0fba57440b2828d058228cc17781f3106e2064234846508ce0baa177c67d0cee2cc2176c14312da172a117c22f0ad600c435487dd166908be2b5822f0bf21b22117c56b05da1efc16086770062086c23184690b2228cc11742ed843600c41468b62845f258c4dd86a903e608bc39d831705da1a6c59242ed95fa261c5394031832a29440ca8031106e2932018c195043615ac160846308d21194341800b00621b1c52886c90f72290434987e50bf218a431785c9147e275c4b689611fb90b0610d819505820bb452689fd18d20b7c0928195147a15ac231846908ca1b2451995d30bf218a452087b9147e1a6c3f2829902e10bb605f828d144d0b96a7988248583086c0ca82e484370654518856b058215ac0ca8a310d52086c1548ad0843715ac0ca8a310d521f74562867703e62b0436485f90c46086c34d8ac685d72cf434e892b0b9d0b9641b82df94a202fc51442c180b22822158c6750bfe086a154c6830d8d0a662e4896b12bd0a362128683089a574435484610d8a0774311801e85172c7c592883916350a2623484650fca174213ec83f163509b634f81f508d2119c300893504d909e623484650fde174213ac1f508d2119c32488c1045109c60be854084df07d423484670d3e1824488826d92da084a131c6850d850986340948884a719a4362424d8d461a9459242238cfa19e450741958ff617e431186290c5e088c0ca422f8cea086a111c6230bf2088c4b0822f0d3e084c4ba88c12a020934129826104c5099e5048677025a164a131c46315ae002c3dc81711fba04944df8a2884c31a7c1098975118254040b5896103ea11a4233881920e6244411e867304b620fc12c425b957a487c504425988c6002c3dc8171024a26fc51142538c522cd4128c83f165909363118629044608bc2fc869f042625d44609501049a09445988837166909460fa846908ce24d4339867715a22c24a348a26849b1a7c1098975118254044b081f508c611a40a1881707ca2cc4568878f0b2608f409289bf144d08c63df86750b21088e31185f912da088c31e8213045f2d04112c83f1675088e314862304461a8c34f8b12844725b42fc81f508d2119c1098b2904362cf4111895f122a20645a042238bf2118c2348593024a04b46348a1c8437118c2348467102e1efc9a2897a842711a4232816b0b950656234846513d2279c34f819512da17243f289fa832b07d42348467126a27dc0ca86730cee279490f89d083e31ee4005419588ce11a449a89f70d06258423185910f721f0c40189da82fb15243644177883e545a0b8c5970c7e16620acc83d10ae20f40a2c84b10823b920a1c46708d2244209bc63f0c7a1f942e441278d0620c208cc0a919c202ca08ac6a9012208da089c521192d04460c295e703ce03bc079807a820f46049e082a1273903ee15b80b281db49ec90f84d92a6900de01b80ed16d604c45e440ed825604bc633403798862ebc0968e54802b005401b40eb802a1f2a074c0151191038600a88d4817f005444d40a9802a16fa053c0150b8d005e00a80168147005437b4093802a1472048c0150a31023600a817c810b005428b4081802a065203dc01509f101e600a84f680e700540a1406f802a11ea036c01504f901ae00a81f08057005401540678f0e20b2032c78b05a50176315926280b31aa4a8440558fd20002020c67f0c6d00fe9b6938f053e45d201ec42b0fb5009e21486c0804709a49b7401d85560be200aca5f14d6008c37586e30e821bc4131801d0dea098401e8041002a117c22e80270216040c2b58569146e13344c294950e320b2caf79450804f00fc1c987d90d8d0056020803d0dd61b8c3a0831704c609848ac810b020a1b2467a8055002a076c39a8058802b009c37186f50fae1bc43b9803d002a007405089b909ba18a44e5953d1332269c93440598dc61bd418b803d00820984375874104c6456408586c900aa1f5c07f8985020a1bc43b9831520a2005404f81db0c5618945df848f133214b44d393f127324adc90880a72839009e00a80270a5d0156371826704c2107c5b683670b4e3df2023c3b911c101065308a631072299201ec03d0de21bac37186f5169e2d2c41c8b44807b00f45b0884516a900f6427803c807f19443299450807b20ec5ad4039a9ee199a01bc4f9291500ce34688308063188caa6400180024c4a004c6ed0ee9000600092ef00624b6c01b91510eae00249668033246200f407f91db007e16840858075007100fe01892db00124b3401b915101fe476c3ab800125de13942698039a60a4bf4aa4893128ea00e40829198807b00cc9188009259a1d5c01b915100624b6c00092ef25d20a7401f930b007a134c97e849d00da49e201ec009259a00c496d92e9053a00cc9188757006e45442dc803c807f0024966803125b64ba414e803722a200cc91880450eae139caaf803d81da49e2019c03125b600249668757006e454400092ef007a4c2c032892329d21d1c27284d3260a4bf4aa48032807b00dc18591508013) (q (ReplayFast.packedGroup 6 0x8f4095922684df19fc18686c90c5627ec1188b41102e19f41378300861b00c45768231168219fc18689fb0c5618141a38b632b7a100c3658ab514a22c943f4817312ae21e49564347861a27ec2a481f3102e19f41a388dd14a10d1e1188b4100622bb4302846308d21194233869f122a24ec25f430d861a24ec49e894d128a15241188b4108c611942338569138a2c34592867b0a1e1a6c3ce8540861b00c457682311682181c2a4835e85f311a423282f885bf081459a4251840a094459a82190d0a0804018846508ce0c3436286c905be27ec57686930a92181c1098b2512e221ac2a180e5062a2a4a186c15704321a1493e8201046200c423184650b4e1e242d282df13f62a8c5b1816b0f824a7443c93c684a30814111c23116810816186820504a220dc1118789143108161ac8205061a0d1c118803108d2119450d8a0d143a27f430287e50b9225d44b58837121a26ac513800b12ce1ee4501897d140a56f44e883c310290d66102830d046202fc50d883711ba007c513434784621a743528a1d017e2902144c7bb15490816185820505110c361858289907e2b32102c8370446081411287e50d3a08c4018846908ca0a24ade86cb00020b2c30285c912ea243441f8b2d14922ac44b3897d153d0a2614486050c122782144c7e50d3a11a423285c912ea230441f8a4913e2094e2238206844720fc5ab4207847a1e3a102c2250fca094c10081f3046257440b282890cfa0c34102801f124a088a102c67d089a574423183b10002081c102862b03ae2cc457d918d24b2149c4c0430d8cd2261406d86a9006211a42339527104e15245758a77163d0896118822485171124830425383e619ec19c828b061a10841a38359046207cc33d833905160c342108347165219fc35482530d890d66118803115c619ec0f9881908d211942338a410d4a2444589894f0a96150c072831115110d1e19c8231006209d414486050c1205944f095d10596086c3be8aa6861b08c40188a73061a299a19cc231061600c455c8ac7061b181413a428b8cf607cc118828b061a1aa4ae8882702ca0934144c81908d2119c34e892b05110c3605d867b03e62064018846908ce0c3434e82750c92181445a82cb13510c3633d81f3103208c4018846308d2119c5718a410d4a245c4a48b130a961442145c67b03e62064118846908ce17e412982751652290431586a513d2192411e828a84eb2064234846508ce1a743f2896e84a717e433d81f32ba20594129826790321a74176425384622ca4315801f049b20dc59e42318062118c23282530c3a099c118833909fa0934ae895eb0bba177c18b8275155229c459a87e701764f249a791c084eb099c129831704620ce433d86250bf2118c234830d068e04b42c9895f04ea2d8c53f87bf0bb509d60f9846908ce206448a86a1106e2c7a126c23104a618941268275061a04b41a3c9f7106e27ea13ac26704620ce433d81f304a6189430e846908ce279c51f823d166a20643528915115626a418b8a70849b099c11883390cf607cc12986250c3a11a4233824d13ce28fc11e8b3510321a94223891504ea22ac0b49575041a2aa454d840d067b112477f424d84620ce433d82530c4a17e423184690b26257c4b48963116a26ec186833d049a293420e87bf1fde292219ec34713ed0c3619c86a70d060c3419e43478cf6118c234859312c626ec20e87bf1fde27c2126c231067219ec0f9846904990ce611881f304a6189430e85f90d4e118c23484670e762bec4f28677025a164c4af8af5161a206419c424d88ce08f47d783df049908c6353834704620d621baca230aa62852118c2310a920dae3539508868f08c42a486a72a1208c40188a0d0a962852118c2530c3a17e4018834706d6286c506833d046225944a0835e86e319cc28885290b250dae1338cf50d0a1a9c3e2435f88c6119425f434784a617e4018846308ca0d1c4b2894106be0dac25f8ada86d751a4133435f8d4e0d621a3c6a7068e0d6639d8a0e868f099c129861d068e51a457d434784ce1a1493e812504a617e423184690b2605c433a87b9001651a458442318462289a19ec67304ce094c2fc846308d2119c4c0800b0eb21ee4160423188c611a4118430d8a921b1a133c30b04ce2b4441b8ad684cf099c2a486a70551099e185826715810bae08981751051099e129830b0d4e0c34518826705d657ac5528ad7067a1f9c11b85df00010bae18582ea84cf0c2c1868a3104a618944ef861d158a17e4af58aa504ce0bae3508ad684cf0c2c231846908ca119c19e956301b6150c4a7895105d6258413342eb861600c4342858b15a219d4175433d88ca119c219845315ae2a043f3878b13050c3618582530bf200c455c8acd0d461194233830d127625342a0878115ad0cee231846908ce19e419d428b916a26a2129c6a70d6a1a9c129828b1092209c5b1428ba4c60c2c56642538d4e0c2c1298827106e2b42129d2630d4e094c353882705150cee3af91c684e307cc50a425384a609c40f988390d8a1a0c51342718f021a8440c846508ce050c4a782708447088c513867b16110ce6350891485db11a423282ec866f1a04201430b90aa0c2a198c5692a150c3623184650aa612fa185c84316b90c262f7873706e10936126891486032ec452842f982864d4a177c23f118d) (ReplayFast.packedGroup 6 0x1166305861717d9114e335866d1e4d0bd63f382f488430ed41c0440d830200aa204c84b10a63432004c633017a167c36f8008880f008408e934887d7214c4208f6687bf574c43095348773215468143b190863d9a1d0c83f1db10ae618782b90ee90e163c2953687071db43b5806a86f31e144c843779db21f9c73e43759ece1f9c752435f86be37321b8cd430fce362a130c62f04c105e6315817886030be4180435f8fce36921accc4d190d0b6616682d908150d1e71787e7156d0a261448d0686770edc94b4339907e3da2186c81d29750a16091802a806300c4142400d80620032185c03110b10c0601886d885f300c443142eda46e3c3216fc12b025a399a158d34f299a5432147c67d0ad90a3675186cb20fe0002144c7e7199109f6ad1829300fa49b213cc0e511fd012e34288d32846012c22881150156558a13ac6a30f0a039432094311321007e354844d084a007c147882684e31a1c0538485239504de21783870912325c38a882a806300c409b426f8d1201b4414426d847e1902133c7850886566212dc12b0786512211dc6ab010208ea0f8c7410e121c1c2cf4031908200c40f88b5081d71aac2c6844d28be31a4075823684b315f40c881411bcd09460bf8189015108963da822381e603bc0154213840a114434582332856063c32b80a90232050a102c0f32bb507c64298b5c826f00c409b8b50828701cca914137806220fc5a340e188461134070404f88621a44027821d00a616b424887110b3d016613f8384806300c40a18137042601641028a290d0a33d493e8423016a04940f886c1161907c6231846908ce0dc2018c137040a00c40f885fd15d9050e0a181f1826e088a0a1c13702861a7c11281f104a205ac4fd425180b204dc0a182250d3e07c40b98ab508920594102867703e60f443be95bd07de2d8c13783a083e3081433b81f300b2118c23484650b960bb44b6881712c22d8c0f88590844b17fc1024143840a00c41128a350bfe050a112c205026e17f45288143826e084c02c820508ca119c4c295d101b605943598b24826f0164102846308d22064112869d026e07cc33b825112be09640a185fd04ce0be42c9859102ca1fbc09281310f72574451687a91455050e34e8819028625b402c8205006228d4ae8816504ce09e43008aa721a2278212cc2250d3a206410281370cee07cc0a188b904a222ac02c8031043e111c1038259059627845179099154e559454b4259826e0894102867703e617f413a4137844a0814018813704b2096c50685fd04e224944fe425b84b251a402c4259826e089434e821300b20814018825904fa0a2456d8a0f0bfa1a1405f825b147209b44f24289826e089434e8059040a00c42318469051a07d41448943128e25ac4b182b10d0a02fc93e8a35024a17f42c942b180b20814018846908ca28344fe85fd144a5742144c21300b2118c233850f0a221d7c144428d826e089434e881904260164231846704a20cec4a18511051302d467a8a2284fb016423184671612289c67a80bf016a293428881f504a2250a12cc2250d3a20641098059040a1604018846308d2119c34189810eb2325c12c85f90bfa1c5c56d9035238d096602c800b0f7226043ac869d040a118c234846508ce16444af896512d609444a485cb03ea143c0b295d1147108c61558544826f09f41028673044a1a74109805908ca119c09b895f129a15043c08a2328d22c0a09bc2250462081433a869d042601642328467026e25c443585410f0209645ab4231840a19d433980310bf217f43648aeb141a149456d4137844a119409b4213840a084c33a86770ce601641188a27161209360698cf48463084c1028677006208c41ba8a0c8463016400587b90a92084c33486c90bf2093410286730462118c232927d024a05c44af896b243e04dc57e424d8426081433a86770ce62d8c586921f1451084e2a4823100621b242fc821315c62bb412686c70d5209c451a424d80621a0c41b8aea8427084c592855316b9084e2a482130d8e1aa434986c90bf208142c082310062093431b825b051207cc13a428993fa09c60fa827484b70164102846308d2119493e8423024a1df42c9895f12d609442e481f50fde28b2126c2311626154c59d421384621a0c12d824d0d02152436485f904b61a14109827484b71a0412d854b161909be40b87df05f1096e3408af50aae2c6a109c1f3141e152c1384059840a08c4185803108d211942338ab9158e17f410989df15ae206434e825b14621aa48688aa50fde17244b6826f0a9201643638a090cd20a32137c30b15820c2c56b8231158e084c4ef825b14624344552820500622ae42fe846908ca1a743f785c928da271c753897110d6119c2a1878b01b62364540425b861607d41188ac715ae1a741028339056219cc33b825a84270c2c1188ac7042628240f982050cee04b42318031157217f4234859312be2b5c128c46908ce206434e891484270814118830b158e00c455c85fd08c611a41008251042625b44b085930ce619d412dc25b15a1084e118830b158e2b5c34e820500622ae42fe846908ca084c2e58a3102ca05b4354828884a31a14102830b024a04bc5088a94840b0c2c128820515ad0946102825105be28a41188463061a1b2431589fb04de2d8c005801f12ce169c2d18a511546)))) (q (q (ReplayFast.packedGroup 6 0x2f0418b857a85eb272447789c7120e0bd22bdc57b062a2f022bdcb9717ea2e945ea87630c362dbc33d841901765514474891b0af5186e5cb8bf5174a2fe430d883917ed186e5fa87831782186c5be80eb00e62fbc5dc8ea7139223bc5378b908c372fd45ea86a517c2153c27f460b8a9e1a8c27f4607abd6007a300c4291422050405495288beb238ca3f45f3907e2fe22f8c32106dd17be22e94df07ad179e4218bfc8b07160c5fe85db90862f0a2e8c001289a4c42173d34b05cd17369e593f7097645b2272c4e51755171e27d85a88b7f45dc25d93d48b7b1e143c18be48b07215441f8bc48af70b545f0455f907e2fea235c46b24e515660b5847c89330eb423ec5bd0ad9119e31f88708777055410540738d22517c93d8073040a0c54062817705ae02b4051847c8427084c45542f193523712119c4511d61055642b8154840f0eec24c4155843a05540fd844d0a32206c21282072a7249eca9a95d318d2517c38780fd0eea08cc3a9840b071618ca109c96b19d9081e23380df04260c5c33683eb09ae116434a89a9115a262c17886ba838b21042bd4155840e055410e854d01be14641f595d30f721a4410986970cda07142ac8d0f24fa05ac18a81251c72110c3f588051eb6055c1e1857a838b037c1f582130d2e19b435d8989284a14243c78443062a03820aac2070abe087406f851907d654d4ae9870f0eea1d3c37684d90d22084c33681550d72037c35687f524fa0004a6181c48abf146493d820781be084c34b85bf07d6157c2ac86b91082343c7718c911bae26a44559425040e110c18a8e388abf19b42e3855f0d76262c45685831352135a2e3c66d02ab1424122816b088e05522dfc317043916f60958f768427180c1f541438fee20043f5408582da1fbc6764073840a084c0778085028601cc1f780cb015202449f345af84d209fc95d42df81fa517a15bc2df188e04bc63d40f5856e03d22d5c16d0fd217322ced5cb0ffa31a228ec8570a3916664298f4c8b2f1d8c770458b90a6215c5e144d79082135a2c4ccaf0eca343207ac44f2a2d03c607880f50055161e23a941e81bf037c10e4585877a0efc5d640df862a037a2afc24b048a304221ec43d2b35037e06f851689ff0aac22184f50f0a381a06fc21d09fe037c075851881bf037c2a6c2450a132104284417798d2206c21181f9089205dc0fe815e89ff037c28b846784961166420858288a721042af41c590664c2206fc0df01c3214c28040df89fe037c22989670cd208742129477105a1c3c33686b10ce2153428b84590eea038493e874f024a169ca2f930908ce33cc0e28e6088a72104229454d8cda19c493d845889ff13fc06f452f8ec62dd226bc8531bad117e3b28f7088b3214c63940df81be082e42088531e7106460b483b71009037e10e8519084a2104356820b0a12113435595eb0936118411b858d0f2e15f40c880ff04460f5c0cb802d12ce116406f82f18a9a15643d340dfa5fe451c96993030c7609fc25480de8417145c28c881b1082087434c8443062e082c2c181f92a6a574c0768c6928be049416b82f112ce05dc22c857d21ae05a4000880910090bc6a9a95d30e1e1dd43a78c69024a517c212857b10c21e2430b81c58d3257342be844908c203f40e282f084170c5c28b842508be15ec4b3833d0d32082ca6b885311723d6c2978dd688bf1a6410f85170ada22aca12864109ae117c277458390a632422bec8531d61135e2ac84d68af7214c739420b8d3236ac750820b0a9a3a722b1c9a901760a1a2afc84b192514be45680288a5b111440c91e081c31aac07580e12901119e3c584668a5313945d342f1a3aa0bc498445278ebe1d8c5cd45258ebe1d8c65845218786126228fcc7918761e2c64844e199721e0465e44d79a1e19047a640df8b76177c2ee800125e21c7406f449b82061632184c05309ad08ee2ba8308838b08ec64e41a18342071212dc41504b510ee1e584e087ff109c1ff4177889205da08ac4510229086e2dd821a84b310e421d4225834a126a105c66d0415087642b84c0841702ec105415385264562040c6ab04b2054c06580c50446020411a41538d5609640a982250102088c10e41538852054c10a451d90a63b1a232cdd70ebe376213dc7831d990876a1583f908ca1f22026c27b00a2013410e4197ab46065a11dd23d23ca0e442f94197832e3e5c11d45179082145a28cc8531082212c7b8451790a62ff2287c83f1a5514264298d0e8a03210471c430d88920c3227fc66f0cda210479d44f9a8ee20ac34495e889ef198420544e58f022e82271c6df28b508ee0cb8c9f047513861db83c31a59137e2d885b30f9a1232159c2b30165135eabb931f1061134e04384d322ba0a7c9bd44d38546455a266d2e5258e0a7496b44cb810e4eac14e9388898b06d489541c5a5c644ac8a081c5229107f60fe949c828b215c0a244c19082214c77144a38d12188224ed55729b1125e2448715142d10ee21d843519a1118e4208f5a861310bc326857b105a118ca3b4187830e1aac184954a891f4bac3b892f4890b07f481544818092014c0f4447f80a60582178c2f125a911f699f859e88f73b4c72687bf1c8d11e61db8d3c87ff0ffc50944699112469c2d744678f063c6a232c64f01650ad615a82e6881b062c20644638eda1f6a22fc61717c9) (ReplayFast.packedGroup 6 0x44468495eb1ebe1f9447f937901b60e549364111847a039464482df23d503de718910b1eda10948838f450f2e1e2c96440f38fe60e9a004cfa9062a1a940c980f71f52002407983d3033620fc7568111076a27fc998910e81e73fec3528fa9084a03cc883800907a21e5c0c981411266066c85986cb0556104c134905f20c64de485e9084833720fc6c841418326050485982ab082609a482f9063217a066a0a0cfd31b2220640a0419b9996110c1558e9908da03940b195370bea23b20a0c2ab194234dc6be814103ea0394209853281e720fc07941419a6e0c746a240f79f5256f40044073813e01ca079cdd31cde364413483c10f2e064c9dc8f29266d01ce31681ee80133ea418a8fa9001203dc15f80730d1a11340fd84251036408c075d5af105a1da41a7840b015e09942c68a3b24d901ce039883f1ba60a3471a40739f5203dc0c9879700121a4490f80eb02ae31a4a2f80730c020504027863501e649b403f8dbd03360424275419b8e8e2f34a0440f79f520c5407b860b00123ed407b945f020a042416f8fa928d215ec34880090c020afc3cb819303360eac3c9807f00fa47dc9d7937f275214dc0c28e9887570eac0e381b122750eae8b181af25290afe7d48425067a00220cdcca11a4e35cc52e8d7c832f0f3419094830e82570c395819a80133ea418a8ffb1f520eac35880090d1a1094aad81930f2e1134a3483d70d6e17cc0cb858d01b603f4859843b057e0eb436142bf9032104c84e9337237609a415f8d271a8a111489f443b9d5a04441d6937e875703dc7d4800928d21ac434684252ab611fc1eb91ed0b3e10ec3cb8193075609a499b46b19f520024a34868d084a03dcaad86b12bd61ade3cb85f32166064c346883f082610946468d911ec60f0c09582690c1204c491f93691eae169c416447f88fe2eca358d4690c1720fc8f6459f97222e9413483c10f064ccc998933680133ea418a800888ff330411e8c488757328411e8c1e80133fec7d4847f0af61ac4004860b1bb630e46f58e131a4e04ac05d83aa82bf09a491f40099f5211fc0c9844d03f6109440d80eb18d2517c026800908160b5c05683d70b3e1b7437285ad02be1d0414a8109020a13cc8ac8d651b2235cc6a28d7d0cd6361a358c0730c161a9641f8e348c1720fc146cc8d1e6a0a347a4447f88fe3ffa1d5c763075511fe7fd883f1c6a3d243058f3488db37ac74c860b1d1d0a363b1828d0cf602ec474891b05a9119e298935c826304c43e1939b08e10a3620c959e81ef3fec7d486b1089a03dc146846d032e1e5c0c992d9107e04420c9c6c11d2e38d20c2ce1d04fe35f2088ce351d5a09fc6c840f78d6203dc7d4844d08563bfa07bc6b103263ea4499844d051a579c0c2943707a20b7c08180ff01fa079c3258657022203dc35286d10a560c9c23f419383260c540c9846728d21a34358844d0f2e1adc21294448d6f57ac85985f3107e109471a8c8d1e923d8c09587850c1248bc98494c31059119e0c983150d62064c23386b701d60a3614686d70d96015475644678d62064c03986b6832731c472483db0daa35520c7c4671149029e0c9818f014d1b5e3658f8900011b4e3e181312132518489346b7907e1b4a352c6b70d4a1b5613483c1284d1ac67fd86b11ffd1b4e71a8c8d0e663cd2361c3c31c791b063c190da8d6f397c6ed873318911ac63588315107e38d48018f488d670d8441646b198e23b7a355c169076e27ba352cd27183e1ccc6b9453192b24d5c29845478aa6151a324c47110de192200ec01d070a3d2234bc0e50f0a5194345c8f12a6d1a1e1e4881e8cdf155c442404d88621a44aa7804c8cdb3f2ca6994648cd73a9c4a985b6830f061caf24653852e0e9a180c31d103242f447b8833120e0e02141c78b13990a061349332845b20642b789131d4d045e3c2854f09ea1d7c33c881703ea1a8c22189910a8a253c4aa83dd055a0abc4a289b71222230447982d5283e3fbc11682f700761c043d5811705020a0c18040598fd20ed40b98fcb28d60162324c415218d18f6af494bc8c430424043461b812e00aa1bcc0e506f104d62ab81348b0704f40a6802a87bf1a44a1f952107bd157e1e3845a845f15bc2ff822e89ff13d43c584fe8a4f4e848b382a3268513fe33988190fca15bc4898834893711c49bb92808157160c30d80ab0d4e126c27f89c50552194a27fc83f093702ac2c1861b09fe2ff424d863d062e126c82b89850eee149c5f28bab0f2e153c2de81032801126e353868309361b1a27fc31717fa2f6c18a8b81173a18845d540ab8b060c5c27f85830c3602ac00f855e815713fc2c1861b015620fc5eb40ab8c9202ac2af4653906e2fea055c3151302002c26c870f0eea1bb43fa8797107e2fc45bf959517c62e9c3f2878b01ca472490a951b015603e2324c6490abf20dc2af464999ea0c543cb86490f1204243644649937e002c3e7831519ea260416b870f01da24640bb8fb5052a1d0408480fd020a45645c98b83171a29745b944ff8b060c5c2c1861b09fe007c5fe863f90922ffa27fc58309fe2f6a31ec84917b113fe5fe8b8117e62e7434f8be50a9e13fc18a8baa84631e2c07282308c771f9c5db46338d365642203c8551789057e40d81f918d2169c0af933f080d18863058be485eb0bd441a45b78d3613d42a585b68c37)) (q (ReplayFast.packedGroup 6 0x10ec65d433584f60cd2235cdff01ca3b3a07ac3cf01e9119e30485aa88cb19cc33742f593e60bd2098c41502610a0e9a7828288c71a6c2a34197883e065a103c249040d10de21b855e88a71a8c3ff4271801e09c208cc0190231110633b8fa686831a7499c42d98bf20d02002c00505b110f610e8fa8812b0cbc04a4029865e00a20aac4fd02a90bae26a82ea84e3004c138411980420462033c81d00cd10ee1e684e0886b269477581ee88430e740f344178eca165a204c7611e750f8e9fd93cb0a1a470a099c17f0265011e79c80471b290d8e3f287e918a10cf618e83af0c9101ce0a88072863f0e74a8d88b701b10bee02c8c2085f3199417d42f3886a333a164c0970c2a4192162c4651b810a463df8c5881eb0c84148858303fe03d20a4c58f02910a1e1b1936282930524768425f8c762fca107c419050e083a122c7e51a9108aea6d85c30b8245aa114d493061d082e25993e482cf06ac26241499d961e0476a41458eea578c333409581d602542a6851681c705cc9c640df8e720d3206ec0e50cd9025628b8095083e0cf428c80eb005216ec0ce809501ba05ac30186ad08d50376145840912ce16ec3568635033a180c939816d10a6333204ac1450b160c641c381550a3900a61f5821d01d600a406e8509048213f406f83d3012a116206ec21d005213f406f83d301c20f8c18b80dd012a114c07181491baa20ec6eb4149855626a420c88ab0ac650943b286411e95038e42788450e66376206ec4fd01be445422c84d70e6626a445594250c821e9a014c3e300520374120820b136a116206ec02907c60874070820b0a32107c3be82c51082110c2be859901ca190480188bd1b2a23bc17940958f6e052477b80c5019602a4206809703cd00a61f18029048a145a014c21d07c6038406f94690a2e00a430b8516805300a44b385188053110c34c81f5083e146422c868d058a56bc4168671055610643ac87b9059204b4014825f115622bc456942512c6262c320822b0452535c0b885950d760374071816708ee191c2b8855b012a0c7c58b82f885930b24801846285933cf44228f3e84bf1064155844303ea04b401488ab116222bca1288e712c608ac11494d702e2165406e80e302ce191c2b88095112e0c7c12f892d05f2248401d82c88827026c30d43cd879a1e2c3c28d0e879b0f3467d43e381d614221e6c78319f10bce15582f2877723c421e411781ca045a1c2c781186903ae0e2885701d63f94260427b8f1609ea1bbc7e506ed0d1e993896c866b1e1476740eb8a320874215881b03f6113418b84610a2e0f341dd868d01d50bee3318a84858b0e1c26b42858776145a113c6cb00022adc3f4834683bf3d3c3c28f70819f10e422040c988864c62053c09b03be0a1200ec009044e3ea418a8c3705f651a418b8009082e11b421d80a701b6040c07e8edd19163dbc0f984450039029e7d48385089a50ac32b864b24da1634004831705f60c5420b8c370f2e029c2b3810923c621e429880cf1072363c7a380c91ec1033e6c88f491ec603261348420814f3ea41c2844d2856195c325926d0b1a002418a831705f651a420b846d0192322c6c78f6f03e609a487f8467014e3aaa064c0091f520c5418b82fb28d20e1420b846d0556104c226942b0cae192c936858d186e205c41c8d91191a09a40f98467217a033c06480911d59007621d84150556007447688e3066a363c13483e30f460b1219ac67d06690f8e04393570f190e167d4831505f651a418b8009044e30dc1f1841708da0e1423e8f4710723d2223ec46d1b363f0c33e88391ba6342c072833488db3dd4719441790a23daa19ac761055654dc19a88ec870b322c6158c0d183e31dc20b8761055609a422182c52b6a0e1219ac417102e26dc19a438581ca0e12220c2430c19108624a935487030e049b842fb80120bec7298d8e85f700240ac8317062a1ddc5b38797186e10849ba910b05f609a421dd05d1ba10bee17d8e6c88433ca4a094401868245c21d6c3ef12ed0e76009800f03450e069c9829f22f10d6e9db938f054245d21a1d36d276e0a8c8ba43418b9a12dc25e9166860301dca5a840085eb48ac90b81b722550b9e008800f0d5d0b0e0088a1e8133027404c802a857f046ca8842a7ab460f9c08642a5810a468c753428d86b60e72004c009062e3ea2141cc9705cd07de2b7892b1f95066e00093ed27ae4ffc25582ca810b1a740424193a0ca079a0c7c4470fca1fda0a0c41305560a0a099c327027e4f9a088c23f045d03de09581d1031e11f2017c44511c900260048f6d18e23b6c01781931b1a3aa422087e71e8a1a843c582f4805f31c40048edb084a0cf40048e6b1eda373c6388edb01ee06946c6910b022205047548193063a1f9c1e0841310320aac13f842111ea2414484825511c623ec29688df118a0b0c1a1834103e607dc15294ad005e1f0c0994141801231c476d95bd01ed04460048e6b1b1a0f048858c711db603dc6e78f6d084a044481492bd07a23aa40a08193862a38c20a0c4410782104c155830081ef00247358f6d18e23b6c5fa83c31b1a442c07b8ea90fce0c7418a8e3104fe0e0448488df054d04466c68e6b1b9e0134aad8c890d121b4c7aa40f7801231c476d8315001231c476d8bf501ee373c71882ab0892442c7b6842508c2441c7a287970f16) (q (ReplayFast.packedGroup 6 0x3a9227ccd0319de343c34d84f51032129a264c01f0992340c6078d0f2112112c224843b054a3332264c4c919223d9c844844b089238e406e82728993007c26481a5003e320c8448cf51f6a112c22487971c561b840ce8375020a0eac45f44c9888e1a8c0d2816b0fca0d044ba946d051623044e38273033a1b2ca3288350a7614fc95484c92545094e00f8cff1e7a3d447ad87e504a631f4844844b08920bc671289c104e5094e7918f5b047a094c45f88b91c4a22b418882f084fb17e4215882d0f7251dc3ac86a70c4a188c05586c702e315244e28ecd1da23b1c75d867308ea507c4a389631fba05c40fdcc5d024a1262058c56304fa330c0fd86a9258239c440d868309f2392c00f95d1130a002c4c082a9104e473c2ea80b1267e146c27d4533a58239c413e8cc30ac610c40258e73043638fa13ec27d258239c213ec58f1cd209f4625858d047e392c11e8bb5062a56f473985331cc5163e13e8c4b0b1a08fc725823d176a291c2b1458d8b1613e4725458b9ce6158c4e288371ce20c541548e631bba1a9c45f87e51cd100a60148c36830b00a40c2400980520022055c0290155161e0148b668afb00a4417455d805215722bdc0291d11159e0148f5e84ab00a412a456580523b6a2b1c0291cd5157e0148dce8ab700a46c6455580523a622a8c0291c6115360148c888a8f00a47aa454380523aa22a0c0291e2114c60148f6e87bf00a478743bd80523c4a13ec0291cd613e47258685085a39cc1de821f062a398c6ee878b04f90ef67398531176a0ef41ef8540826756c40a581330c560314128841303d1150641b8e708a6737744e08e3e8a6300a41de8da31cd61a141218e4b138a39cc22386c7062a398c3538ddd1cd203943c5816b0d1603221dec029136239aa112c3db077a08941cf92248a5b01fc03884ec8a57155c2a98c6e8a3b00a40558249047a2afc66a854f19b9146662e8243181d145e4268855191d09ee13d83448a1322eca3685ce88fb111c3c087e508f90d261a48ee488fb1a6c41a89c7139251b4435847d0b91138635184e089df17a429544eb8822247c53e425789ea095c4c844998d0a2842241ce0f20ae33aa23bce0d1de609d477e42f983e619ec40c84f508ee171417c44779c1211dc71242f999ca11dc67f41118222210c2774111808e0076014801c808f011c088885521a2237442184988223011c86886cb20ae03a427c82f90d0627e4a4b8797108639042758dde808f2154241831d09f2140421c823f10860444a688569008d14064218c9089f3210c739448390aa213442184831ee1135e340861e8907120c26b884310aa39ca275ce5d1cca1fa43c290f089af210c27584d709df21547b344d789ae215401480090c5627ac7a68f391a1e324427a84ef062638e2277c69b04da039445e886b0d9215242b58543092a3c5a275c4d710aa04467b38d0f1eb6044464844d78052002486888dd10aa12667b38eb11eb60cf464844538f1605f42294483908621546eb445988b2502c9dd880b28351166a89940d10224ef2200c76319a90b6620082d90b9a12e49e7443f887e36143e08d34887f1efc3e18d3887034ac49048221261d00fe1c08823007d0fae35386b4877f18bc2b24363907e393a17cc84d05f10d6611591591a9509ee426827a86530ca44268554868b0d141a4c83f10863b821a2cee510aa3dc2194cd9310aa356218ec8431a1d0c6e99f879085f3210c73a42f393923a9a16ac849106e38e2142c5fd240909ee424824b906e3b8a120c83f1da908763b0875f1b59085e3c1878b1e95083e41f8cdc817b02f4a7e41c584f6058a036c06d0651058e6fe87811bed0556097812b190103ae3c28d8081c310e4179405586c60d62026d541134a085a014c055043a00a402681c480530c54014404d809a296428b83bf01d5013610e8519084a0134197877d08fe54b418a846102aa29642848459062e038421981f504821054883816309ad01361d4804d14b203ae10e8519084a0a1428b9469070e1a3422c84d7105a10544ee812b04d21ee465f404d94b2013428c847f043a0f440758933062a10941978317220e142422c84d703ea10540aa843f01c2058e18e8269205a0cbc15585af2af60a543ac84f882ab15f442288a0809b1ae410e851901d624cc19783170a12135c1208269009a1162075c05507d5025616a8ece80ab1ab402a831508790156429815508b2015428b824b012a071428c821d084a0a14346882d0f7213ac4ee88af11fa1a5430184ef0a92058c3ac838709ae03ac09584150ce22284280844905561e9c230855107520d141a4820f063609a405a82f91b06120c6b3427d9986368c1698e62828310fc34b40eb849619c424c405590a6087402a877d084a146202ac1550b76116436588a1028203ac284824100a90506450815508b2050428482410eb5050619785011142087428c842502aa11640f985bb0d960c5c13e87a709ae441c0a08d9504d209fc3f493288933180c24c44eb8bf6292a270c3792862032207bc3c301ed13563f287e91d0112660b68498898b309c6208269182913061ce848082ab0554a3484c10509055628c921f02aa130628c847fa4f60f7a0aac51d02aa162a1efd21f07bd05fe0bf8adc88fb19142a0447789ea18cc4a1858688db1dbc8cf404da8be0134310443b879a) (ReplayFast.packedGroup 6 0x1ebc3d985f7247a0e9a1c6c33304da3b1c0b6816500ba02acae88cef02d63cac94284cf1e6d05b60588f3900ba02ac199807319de111c9428f3702da31cc0958415047a41cc45c88ad1f5e3c8c8e78f2b058f0f0c95f416d84da3b1c19989bf0016498c93d85a7123101ce199826d1d8e0d04944405d858e0174058841f00e61df4748407380e60ccc79c821b1e56132488d407386660174058925302da01ca02ec32f071a0ccc7638a471d8e017474895bd25110176795805d19de005c639833d078e3c8a02ec33312fa242c4b98fcb00ba3c8a1e3c8dd06650e36199838d18e61a1429f92131e550e36100811106661894353884d104e3cda163cec704db210c79c407386663ce422b8073106e3cdc341819124c501ce74883331e7227143f383d30c5601cca8594391dde3cac36595bf12ae3c6a0b6c33321a255941c640478a361404292804702da179c119c12d0d0d05b6023816d082208fc4218f4d04da509448e84371b2905b6023823f045e02c4298842b103613e417788431d6238e41e78321062603d42208d950c5e0f1c063c74725c9011e29284f9018e011c02188431e2d011e2ff856f063a13e4063851b08ae16ec023884d10860d1449284830d0610ac79c8f4d0f7251dc3ac8252818f13e418e85250bce031c163884302ca05b41198a448a7f14fc2ae451b840214fc28d4563801204022aec4f90aba02c42aa85008abb16ec197851b02222dc228dc51b243e11fc0554555a4a6009c055453f818e14042988c69024a1a1c18e453188ae09ea297c84d1a1904be058812f18f914964218f5a8a3721344218f7089f300242be40c789f2002442680c689f31aa4421884d19223dc434287c528bd135600480c6899f1a0c9df44c98d4e189441344838d06200a233c83f00122124298445f81de563a037c0970136076c0f0810501fe01ba225d17727d612bc9ea44338866112c22695a90039112e219843c888341940f7443390aa1022211c7830f0a3a72204c40921a2032c10a9057066a1e5c365823706ef0ddc26a8ed8881318940c344038aa6155c76043e5a402032c1a3c85527b5032e82b8797068208544de8317124a0d1c3c2883f0eee032ca00854f10923cea1a3c849067720fc7a74215842a0cec33f89850d52040c363421590920cec1a08017042a415c7138ba9187a19dc096905706760d0400b8c3d1c42249418b8e171b3e153c27a841901761d8c9054341930a1aa408182a88677215482b822c85e71aa450042c78492104444842658d0609864248344845b20fc6ff4215842a18940ca8187830e19342014215a0ae08b413280e9042a09840218e0c84c3388c70c8e2f0b0243442548475092a525c2548e2f1be21b2c3f493ed29924f2210ac22d20ae38bc71180e90d520984a4b8e0d0aa6125410a422d924a08b482b821f09060b1c7088933108e37d2163c78120ae43446f282651d4e271ca368c6300863802116d0d120ae08b416388471072378400f8dee858f24cc4238de0845b415c3cb822d058e211c6fb42c79266007c41b8e20845b415c3c086a1108e08b44c28933003e036c4c8883910d60bcc716422d8f02153c13290570d5208b46fd862510720b163628683069108b627a86a10ce619ac1168df30ad6437a132d05711ba20fc71442378e8e506210ad0571c5e43446f885690d964f8a102cc2d107e30ba0fec1d91baa20dc6eb41d9907e21246ec41c181ea15820cfc41910da0b1a0c2c0bb2389047e41f8e3a815b1bb4056830c81df1b6c81e40d1898e03444fa913281a3070490d921681970b1406587630811032e22f8f38818b30a43b08c74817f1494655876119e102a62c48cee812730b42978c72810353847f88f810352404a00bc017017e020400e409187564b9a046d16f035e4a9a014c29f0fc5005e0488017012649b200bc017018a032c18b9469017e02340498fd90c9649f408d9015033e01f40848009062a1e5c01485870eee483c9cb940127de14dc0c28554812703f400bc44d08460854a94864b1fb208dc0778017028e2332048c0bf0846081404882152a52192c7ec80ef01260072048c205062a113406580a901a20314048811f064e099437686e50fea194a08fc44d084607e40ec8fd9046e047c00b840b0ca249f20ecc44d0846192c32c81fd24f9029e0ec80a685f30a7c96c877f05f2570c8ec93090e0e1c2c3a3931525da133c2828fe125f2249c29b895b0ab90be60e681b725ce529493b41918bf210ac41687b928ee1d6413e81911d9a3b447638ed70ce613d42b7869b04a63aec31780ab03f625ac2338e7f1dc620641a0863302d607cc66e804b18b907ee339895f2baa11040fd42c192d60d04771425389ea19cc23a854b058106462fc842b003e050c05583d324a656f4317877908c25284219844b032233fc79e8f511eb63a7c4e08e248323064419d82f919de339460782531a1d0cee3cb8f2b06ea3c24370847527b90be635181f505f23ac474884ff1bd90be6463866d0596039471c8c3b1c2a094e2a582f8832333e478d8ef91e823a6c33984750ade0d1c7e54143803e069431b8253028633e47a68f410fca05ac0c7823d051631e4139819d0d963ed419d4143803e17e426481f30cee04b427c86a3047a064479c8f6709ea050c1f284a6832308f4351812d0cee111c3f581910516))))) (q (q (q (ReplayFast.packedGroup 6 0xcc189831702e218bc074843308aa1894365824b085e1a0c3a389b102460b2c0ff800106ee044406f9421069e40fc1238a2081bf3d4caa1905905ba539a019c1710c5e03a4219824b0e8e18944d8801d02460c5c01982cb03fe088c75c8ebf04761f941e7832100023d4c06f81508447215407441ff9a96211c6b5403381d221540194151885e3e7c093403381d20c5c0ea801d02e218bc125842f02020f3c190803301d210cc341881b0e8e048c189831702a215a4081879728ee20b43b582dd000e266c8ac909f073248f40ff843b089507fe23581c5070105460b8862f0e8e1894091831300da48f48ac82db02a1075641f8d5a82030c5c0b889b10c4a0444074801d020209020bec83f19bd04060b889b10c4a0444074824b13620c5c1d08101107e3182080c31706c610bc3418313062e11c441f89651bfe268c1c3947708060cd439840e982e218944d885f9003a0c5c0b681d51da2355c76b8ee30fca03a405887c3078211c44a5881481d30c4c091801d02e218bc3a389b1062e05b412580e903aa3aec7688d570c4a3b5c6fe8cdd00b239fc0be842f079e0c84080803308da01b402e923d08ea459c9d082a1270500ce2eb9077006504062b4810082fb08bc0be83cf01610756312818682fb3d4caa1923d0bae123a074c1710c5e189400e8313062e4344074829302fa061e02383b082fb1b2c3a38d571bfa39fc1bb827f272905668a5930109724baa0a8c7b10219053e2b480d5124a04341618182827f212402e406dabae01b425c84ab22d501b68b384b3278501ae42a852e803b0c5c00e862b087900760358151003a4ecc03640bd838a0cd46ff406d80d6053c09f8151003a01b40ea818702960c4c18b80bd0222056466e8ecd00ba13d462e867b1dae37f4771817d0b89056618b806b0296054405e8111029e04fc00e806d03aa061c0ac867f02460c4c0ff8797066a1b24935856b0caa196432d846907aa09ec3a3842f28ee0c24168838913c64d9c2df871683ff0c5c035814b02a202f408883130459061e11195dc82b301ac0a8814b06260c5c05e81111aa632646ab8d4d1a9e305468f84f50a9e19ec2e28d5a817b01ac0a891cf003901b60358151003a052c03691cf022101b6091806b02a200740f68313062e01b486882f3030e1024ab983770d96355c6fe85231cfd01b60358151003a0c5c189812303da0594036834513d602f43fd81219d763acc6f98eb509c2334a05ec42f103619fc09f814f02a212a43a38309045621e403f840d031a197c19181ff0f8e02f2036c01d0d9215a42b581030e8e237403680b11aae37f47668cdd078203948fa406d90723b246ad8cdf15a637fc08b8ece80d701ac3fd817080d7048c189831702b2048400780cd02e207bc0f482530496206c21787470f2e09b402b848700da01ac14983d509461b2c8379497064a1cf41c1406b872206341ca94970e7a01aa036c42f0ed60ad2035c06d00d509b62da8889059a0f542d8838b071e13da129c56904e1092e18b827a82f30e542e841598d1219fc0ac4121824205e40acc31702b105e636286550b6616c438a93b3091904860918313062e00243a381ef03d227ac3cb84df0caa197409085770aea05e443c810902060acc015818900fa1b2c1ea873d070641ba019d42d091650cc019423b98a63adc1658eb9045e390a10dc64f0bd107ee088847a83071a0439d81830cae50f20fbc64f2465067e1d9835d2761048e18b827b02e2042c364862b03b6078407f81050d0610bc3639477105a195432b876d05a202cc209812329220cac3ed4171862e10f20b6c6250285040608089c500e602ac0809253043e01742b582cb02da05c462e92530a2d05c602e80730156040410f856b059605b411f824b068905b6929868312ce10ac24194770f721d649098143047e3b347688ed70c1e15bc129414398ba14fc641410180e602ac00481010afa1592080c05d09aa19e4004828b062a0f4cad485430ab615441fb827f062e04245f485870abe1ddc2a680bb055646c40cf812520b101ce2b1810100e6090c11e805d138a15ac62e8ed71d76055c34289b10d4e3b443628db30322184420b83450f7e05c2080c073047a04042a68c830d4e0aa40a14101847a090c039816d051609cc0b483150202159c6c48e2b13623d043708dc907760322080c157047a090c039816d062a07dc3488685020107de02e947b085a02d4a7f800909aa15442a385870abe19e4155901e82db31742b2836b1dad050e95c8c8e80e705ac121823d00ba07dc0b6807309aa050c7708c5d2ba61ee416081fa828713540fb816d05160c54139926302861a140c88f711e96270471b41f782ae3174145831518f209cc61d89c1192105b6768828b062a3d6c1788f3c80e7017433c88170d3e090c11e81f500e631742b28499024a3b3427a87bf094d01ce11e805d051601cc139414385f630ea039c679102e1a7c0fa883703ee13d47a6405d84763cac0b68f3904da3b1c02e821b05163a4202ecf3900e633bc11d816d04da3b1c02e80ab066608f46398157106e3cdc00592630f72050a11dcf39223608ec267833284773ce488d826d02da0ccc30e868304f905b61368ec700ba02ac199816d02ca5744677816b02d23cac74886a708924a1479b8683001656bc387838d0c3a24643ed83110476) (ReplayFast.packedGroup 6 0xf6c1ec915307160e3c96c834b059e017c9648029232d05e63cb810b0ad6453c0bc92c5261d05e698481c3245e0f6c1ec874706c205e20a7c03f06261e5c97681f5057a49dc0d4814f25cd06a60dc81ab036a4c24917914f0216041407f9303232e476401d8507014a030443f94e9261e176456f8163a5b2054697c84ab2a91053e189879703ea003418b814f021604748a786bf02a20f6c13d84270d65053e18b80b981721b1a093c4d12b7d02f605e81c51dc50476984914f036e49da06ad30925ce07348a740c7818e072c0d892aa818f4ed40d99294807f00fc06386c8819b19348c140c783ea26c40068317041a031c31484dd019a05741ed8224819b031c26e8629007e06a44d8800d06260474066951120f616b401080d50d5d03360938427018e13743118629041a00fc0d481f51362003418b84c702c61584066814e823b049c21380c709ba188c314820d007e06a40fa89b1001a0c5c08e84c728b2058e1e5839f027d0476213800d0626544483d8021023a03e41b482db0219049e21380c709ba18a401f81a913620034189831702c654441b0907b004203e408682e3024e09ea0b1c163018e18a418981a9007e1374006831707b2033408682c303d654520b1c0c70c52003418b83d9019a00fc0b1814f85ba56949a540cd81aa033416d951502c5031e106803f035207d44d8800d062e053c08280492ad64a3411c867f0b4a031c1ec83db02c60b74ac9948e818f1d1c2d2956b045e109ca2c80c7079608b497240c7873e031c1e48478845f1d1c4448585045e0e7c972422f8e8e08ba11cc14f0092041401f8183091508be266822da49a069c94942258b0a131a106c225001a26c41069283007e06a40fa8313062e18a431184db033a13a411680d506020432116d34b2a2a12440b186db030e0f6c60d9158844b4a0c0a7c03f03520c4c18b8225029e122c9a782e6844b19fc2d1822505c220b413d4163884e17c201fc03f0ad615a40ba86bf021606a44d8800d062e4cb4a47822505c21c440b1836d06de0c841ec4225905209ea01fc5690ad6042c0fa8317007e007402994cd2246123436d86dd04de09ea01fc5690ad6523c084810b035207d44d8800d06260c5c11295770916123433f86db0dba1c2c38a8c1b0d8a473c1378655033a00fc2d9888f07fe109c0bc8368844b014c27481a1239e125c1ed41a9801a1aa41118109020615a42b59563046a08e4a4783f9035211441419577239e2332019c03326cd088e18b80b9176108362d282be83ff4d44151916a83eb0034055831703d70e1c13d41ada48a080c8d741a987da144a0c3c15d0449058e1ed80ab02c61614314862302ba124427484c682c70f6c055932d091212342c284c70c3a13a201fc39f007e0d120a8d277035248ba09ac0ab026a0d144248122827f1b2c000813786e21fa412241358156092428b41238202317208bc5190203092411e8cdc81bf4e8c9d68507237101e6121823d18a900ce0df81c9226100764f982f5003a06a40e19272803b45240d69132801b00cc0b887fb006600740918313062e00340b880df00ba01e475d8ed11aae11d43a3860f279e175c24594cd09124d9c007848103de1b6ca6240df866e037a05cc68304f501e600e800d02e20c5c13d86832426061a006c317087a01e44d88433006600740918313062e037c006810110aa32d466c8c0519aa335c33b84750f0a02e44cf89a1129a25142db941f19b61d7c35382c48203154c2ab8cea81d31c54093406980d238643c28f1e80d31e0c3c08e0e801b21540064031897645da006c31302460074019843301be01e418b800d1d8600c409f8348806337d476080e50f0a1a0c3cb86c92426040c1428ec4801b01e418b8313003a00cc0068df908ea21241a286830f2e37fc0b1813724264f442fe8dfa801b0c5c19a89b1062e01e41898123003a00cc21980df08060694006806918ae3b2c33b847501d202e44d0894512c200c423281350c8a080c307859280630c5c01840b9862e1e94018c7590ebe00c2034c443062e1e1435184f506f203944a68545133e09743d281170eb200c61a286830a29003620181f5149e35346a78d51182a295c68f87850d4613d41bc897908ea19dc072894f12aa15144a288f307d20abc156851108ca0bdc12b80b90eba01a42b985710ade003401890ea81d30c4c091801d006610cc06f831701d235346a782751a3d03a61898123003a00cc21980df00f226c418b80e918aa3b047618df50f0a3f4433b80e50c820f7445c88bd115a23bc4359099041a0bdc2318e45024a09fc76281eb1cf103a6189801d062e01e40748df908ea21241a287971bfe058c09b92ec81d30c4c091801d006610cc06f8079062e09d47658475066a1e5c97694c9261d01e62198033003a048c1898317059601e406f80e91be63acc13a8eb481d3211c23b40df8ad203544f6923b021a0b0ca16407999a6211c674403382e2092c217868328ee054406f810100660c4c18b81710c5e03a421984550c4a1b2c125881b0e8e048c3b7876b284201e43cb81ff1336440c1b887e92b4d07fe1a7835503ce4164afd873c82a3092c21781710d0620b406f810100660c4c18b81710c5e03a421984550496206c3a3812302a21dbc3b582d105ba001c4cd8287069e41648ac4151849610bc1ab817081bf)) (q (ReplayFast.packedGroup 6 0x212468840c78dbe57d2060c7c10f863d6205cc0b1194609a465740a58d060022050c4e90141027604e80a51a3635da052c7610ebe345a04ec05d1a321d946c94099903609ea047c6131e090236058812b025d01e62448c970a7101d635f85d480d34c8c3624063849213aa030d3b72756142c8db405b97c616f45d04045a24a47c414f91e8806b00d48b8403f810e00eea72916c806b00b401884b122d500c625e820a805b45b49fb84b527bd00a61f283de800b00140b8400d8f0603aa002c00d0e8e00ec0188317062626c40fa8005017a10ec51980350dc20f1402d400d807600c418b8313001a26c40fa803f000a00a405e843b008a00d41e2802d0d1e28cc370805b819e104442a8142805b00b498092eb02b2141c0829194808b00ec01f821b09ad00ee18b8313001a26c40fa803f000a00a408581090ad215ac3a3868f091e48f4016803513c6022416e9143224214348a64035817a21546948d7f0f163652018c317062600344d881f5000a00a411181030ad6558c3a380bd08a20f641e492e4805b01a402e40298052092405e40298052147c10a878510aa315a014c0290a3201143c28c03048630c2014c101047a092455f87851969001601f81f506260c5c3cb80050cae1a9c3548029005a00ec01a805b00ba0184981856b0d7a04740b280310242211c7794061807e001432b803b00b60174014802d06261e5c0fa86a70d5200d48a782bd00c24b2416e87a32629018625c839b05f24c3a02dc1f5000a1a9c354803f0cae00ec01a802906261e5c02d93030a0a141c98a82e3232d016e0fa80050d4e1aa401f8657007600d401680290cb619641898797001a042435e9197023a0354286819d07164c541c794dc806b26c4006831700be016c01a405f80f2017c604403b8ad2135a01ac31713620c4c01a806100c600d6121823d0246316c6188c5702d625e2016c029000a1aa432b83130f2e00fc0fa89b1001a0c5c15e810b020a03fc26b82b3005a12a404c810f006a016c901803b00ea090c11e8221024630c44bc8c5680eb0184031c519180a211c6084061820209240be403b807608f402fc24919a9016e28e8519008a153c604824318a90116605824318ad00ee6198c0901ca31ba01ac0ff020a042c981919723b2054401d8507014a49dc060806310fe220c8c7830a805b00fc00286570216135c07f810500521a9c189879703ea56fc0169303232e476497c8507095614dc773402d8d4e56fc08583130f2e26c418b8061011a12ac0474029800a1aa4353865706261e5c01f81f51362003418b92ed073e00a48b4810b020a03fc9e684d723f60acc28e802d00c256fc29593c50a6e31e2016c099005a4f440df81b3006900b627393d4805306ec0d781c90112495c94d93d100c254c4314907a800b0c4c3cb803f03ea26c40068317000a00a402293a5005a4f3408581030ad645a4030805b03924f4496284a1089501160de81b1038e495c94d804522d100b6014800506261e5c01f81f51362003418b82bd00be45a40dd81af0392495c94d93d12c36046c9c3807500c2280419f815d02b64d1c197802d053e09ac3744075895212ccafd93c480bf00a41898797007e017c3a393d4806b495c08d929a80530014189879703ea26c400683170052042c01a8075013a018425580b927722b7c9d440b9837a06c405c85b924ce2b7c92e40b9a5622b7c950409d801a26c40fa83130f2e0014014803501fe0c5c500809d022a02e4a6c8235073e0f2c01481f5006a0c4c3cb8005001a02744d88a01020a03fc0858075022a02e4a6c80c709a208d48fb91bb252a4ea428382210e7614dc6754115837e06f49da84e7277102e692881cb24ca139c9334075a75e06f40d89261254e011608d80450b7228040ad40358052042c00283130f2e01d401a808d8e8e4ff203ac029000a0c4c3cb81f513620c5c0468061096e12ac0478adf2b7e01d4a0485a10bba499c0d392b0811f1d1c9f5408d8052017e0028035813a03fc082810b1362003418b83d904361b1c39d82b30d06045409a4029862e00a42a480b8805300141898797007e07d44d88317005200d402f856b00c1017e1d584a9006100a618989b103ea00fc3cb800500520c5c15e808f22de02349c581bb039249849fc805f095212bcafd93e080bf017c0308629067e1f54043408f800a0c4c3cb803f03ea26c40068317020615ac02d803100c30b2c1f28c6b04923aea018c7470062112c250940880b708d41cf82cb011244ec0d99173258a45da014d23d005212a43a3844a805300a4b0d808d020615acaf04029875655cc1cc8029006b45bc0e393ae8053040c2b586ce800b0c4c3cb803f03ea0af49769045029e00a497380612606042c081856b01aa453c8ec95fb00b64be4257803525b255cc03e8397073253040029543011d0186973904506260af40a8914f097200d496c923d2ae601f41cb839929824be4002954300c2023e4e192c8806b00d415e805f0542023c4e18875259251d416d82dd232e0dec98a4151820a03fc038919723b200ec28380a5018221fca74930f15be53040b14029829e00fc189879725da07d40068317057a05e49818029020a03fc3f0919723b24b6401d8507014a030443f94e9261e2b7c0a8402986261e5c18b800d03ea00fc0a781792606411c82292ed229e) (q (ReplayFast.packedGroup 6 0x5ec053823f033d048e314956b0b4e007cadf812281f310ec0b586e08043008400d80f882e31fec004416785b213cc00f41638aae007a0acc3cb0792355a0a8c50b1889048611e818e81d355dc074848c822b125400f40c3a40e4c32060c6090a41023e104951e8113022400f402d89e200b400f4085a0ae01b6233856280cb037c8d985052369012e276806d003d0106115801e806f11d400f40298c32007a012c9ef1012084c7d7401f9206505c00f82cb0052007c165834107ca562200fc0c3003e19fc01280851761007e012801f00ca048401b804111960f94780404181860094ae886a902b202aca3986372bd6177c08a88a3000100de061802506820f9478a40258182030c00589810e1e00940ac8065008200dc0ae95e90e7e48b2020c0c10096030c005808f004a019409083150ad20cc436487970d1e01042d3883f245e04ac058404b818652fc0258315239e01040b181791c023b9c15d82d28097030c060804b001626040128860809703041c3808f004a52fc00f806502420544025867b0ada397441f817082a3030c15e81790361053e09582c68183023c00f806502420304147856d0cf63bc484c8f03078604aca5f80c31206053c2218331257e3c2a060c025037d023ea5f8159062a2e7c5e98bcf0f0605e41698bc6804b52fc0a880c30d060c5414580c10d4e53fc39d89c5107e11da00fc0c3004a007c1a094be803f030c012800b0f7222bc4b188ab284a05640328121003e259c0d58bd31e0a023c09686770b2a190ca6b81668357007c455942502b220fc145811519c62f3a00fc01f1cba20fc058416785160452012c167004a06c40614025836e009400f80650242059c6748f191cba3c1420e828b0d5604520b3c1b7004a007c4559425106e396c673828b035505460b38150836f009445788a901861aa40db86c70d9219fc2fc80c32ba205940ac8065024218dcaf585df022a00041db87e703a204b478241b7818602161f289c4804b05645e88849179d007e0dc88af11fa22a4061815900ca04840e181bd001601043dc8025003e0454042949b075e096c8888bca804b06e40208159036e06e406188af1152070c0de80410c0e526c4559425004a20fc78441c3837222bc45480c302b20194090867d10922f3c78483c30c1214842ac81652ba233920dec0c302b201940908bd11e161824290816502d6574467341b981860cbc0ac8065037200dc0ae8747245906e68e780c282b3030c0ac91cf0992189449986c9059606f408a81b907a6070c81980010fce05420e1c7470e9106e60ac89330596030c26491cf037106f61e8818d021607b20acc1592b7a059c02041b98ef60dfc3a3931082b3056408a80c300ca048406082cb003e23740dc833d2b063c020acc1c30596056472c81c52b7a06f20e2c1c3059603020e1c0c3089a007cad481bf9cb206f64248e5a81870024061854083730f9478441b7907e2f3a0d8d1cf008101960d8946900c906c64818ebf1206019490f935880cb240c03282cb002e06c2032c90300ca06c60d88eba80cb06dc00b81b113623c5c6728db92b92019477c41b78ac606c648183e5059620fc75f8ce9062a11da0d5cce3022906a60d4880d100250320d4d41b100e502a0b1c16302f3001441f8db882e3087c165858a82cf20fc459416382c60024961416382ce22e427e8447043e0b2c41b8843107e3aec18a89c52a1603040b181711c15058e10f82cb084a1df40b1878f0155058e10f82cb02c6190477a41718c823bea0b3c4fd043e0b2c45689a9024220dc0b3800902ae31a4a9081250156210c0bc817109ea473c77a4179888e20fc163853282e323e4004821f0596058c8e7878908a63bd20b3c541088e087c16581571cb6210c75e89bf0432049405583c3257e473c7854163862a473c702414f9c160c5475e404b9ca242647744037824a26fc01b404182c63afca178f0d029e2f4c025812102c63afc020816702e233a41de817914b62494779417982f239740b383bd02e233a430488af1152081c53481650f7a04520bcc167077a1a0c208842b12ce20b478287b90cee3c1c7d74167825604b40b34171909a1a1c1198f190256059e78289671cb9058e02581211e1a053c5e9860900820ef40b38e5d025610541e1816319d205ac95f8521131a0f844538f1911f6274c00541678082056614580c08083053c5e983bd0596012c09082491d7e0f944e28bb100821b220a7c14f02c60b2c0ac4163877a007c0a84159818256f40a8d3411e31053e1a38f1680970804786804b0596005c75f83e50a7d012e06083bd0d0a3c340258ebf002e49f41658ce9024a56e45e983151ad638341e591ee809735ac1de86851e1a50bc218804b19d2053c5e989b1287e04cc90f8c691b7639747828ef3024a1f0c339846f10de449a0a7cff70d0d04d6a4b8019003629b200ec01d0155034626380d10362059a091c12324bd04be32b86c48247496c2559254824331b441f8c6a822b048473b81151d19048674583e505960c546f181211d060f9409141218af61a042b4812f05960482097c57b01963a2a091ccc704ea3a12090d4ff018104564238e8a821f3d6c4218ed081831b2c000808585da1f943f48e8c806b03040584031810a51ac64d402d805a00c401a4101840a04ac11e8ca681d720fc31f40d5907e) (ReplayFast.packedGroup 6 0x14931821b29fe08243cb80dd0c521d1c011828b0d96067405f82ab011e00bc3f48237087605cc959402f8d961d1c3cb86e106ea5062011c7470f2e02c407280b9005e36243708022805f0aac01740b98e8e0f3405c936e805f00bc5fe822f17c500be221816b024232440178c78824308f40a740e59b8637245cc8caf1a32081407280890786110c0b5823d0256073a06ec0dd051604c41558dc9173232bc6eb820502423712098c1311b863724657822f1bad04c6058815d0f2e054c0988d8917e21b8415b815e82631f940988cff04f23cf2098c0b102ba1f940dc817707820554098808d16e105de0bb8ca2837302c405c826902ef09e46bf41558f2e04c428f923e82a736547ad8f6719222ff41e1811f84d204c206ec0bf0556023c08f8f4d1eb6343c06e8f66823f03bc5bf8d0319fe0f3415240ef8fce09e46bf8f4100b23cf205fcdc31b9232bc6d389c11bad02a6a8d810c81471e843d1941280af03bc22f942d00ad023e7528bbb1d62333474d816b005d021e26c958f00af127c025401d803a0c5416a401d80da0c5400e89811c76260441f8e36803b00740368315000a015c3a395c50fda189cad9856b146618bc27384db0c522494a34873b01de1cac10d83931202196c212800b05ae57a408c8075044e0674043808f170608cc5d58529020d023e1d5843b047a0e1461f4087974e023c65d4057803a17e40368315000a015c4e28e37055210941a086a70f2e387c71c8cbb1c561f940438ba72b7a18bc3658ded022a4fb40b995fb2565021e7158e390fca3674694816b011e1124145846126ae02c4134808701464de41ca928a814714ec29a850914f5023e71c82271bda08f405f8c3a80af00740368315000a032c04784250016015c2b58a330c5e18a4154865b0146034408c84e50f2e03e4054411980da086c3878315000a0a2c3ed80ad061a240405794f1021903463cb80ab123203e414580a9833a0612051c06d00ae15ac10d801d0c5218bc519800b062a1e5c2128683000a0344a2f946918d202a416f811907fa041416b891906c2028c0bb852d0756089a068c0d105161b2c41f94191c5e1fa46f840d182ba20fc9338ddf02aa2eaa047c315023d015e036831500ae0e4c10d80cb003a0014341800b055253fc3cb870f0cb60344047810501fe1b34ab589010eea1d4c05981530c56069e09180ab00e2065e0c281a701f24c3a0c2d2b10f424a920a9c06d0016109418a8005123218dc145807502a606e2047c315019601b402b868329fe0344005801d000a023c91e804b0c62168c1739432811f023c9ab803f03ea20fc71140d19a56348c64a821f1a49023e34194ff084a086c4b3863707a656a41fb808f00962efc26c820922b2143a02bc01d00da0c54002810b0ad21af435f877709b2206c212800b0e1e1dd437687530ea2015c1458967052a143c003866729ee01d48ac82ff06a603440c980aa80eb1174a6f405b8d7e538c03a85d30105015e002806d0ad21ddc005870f0eea1d4400e817510361af40858109062a4d5c430926b0b4e166c055805726b6538c281401d80da0c5400292630d921fec38d8109021615a43a3884900b61ddc26c881b084a002c413870f0d4e1dd40cf86ed0ea655dc8918489002606844b3845d08160cb43be838b0039016e67a8981187a367c70b8763030900c611c87831afe01b40f881971d3609fc18a8dbf138a1d1c3f383b51f26148c1e9805b0ff628cc3148f4100623cf20f8c00504721e0c6e18d7f00da0c5405882691afe0f043a389c50ff628cc3148f411e7a04c441b851f1e9603b40f8423980da3d3411c8f4d0e8e21247a78171001618a431e423980da0c543c18d81019610ec0cb8e9d0e8e08d62b587fb146618a47a180591e7d08cea95825e846302248bb422f8fca09e2064c2ab005f0324478802e841308244468129120108b6680883f19fd07063a381f5022a4f7a07ac42b10361a042b48321079e03d40e084c3041213ba0cac19500d908ae91e8dbf07ce012a0a9c00f0136054a112c41d08360812108c8eb0421088e38f8dbf2a85087e0ef811503ea11f200fcc59006e317c14886750bf215bc2c88965128200dc2fc8c5703de045400f42198eee1dec04e843f281d066692a820323790126024848b0cfe066210bcdb31b6a36bc3c0811527d5085608581e504271b24036420d8d960ddc0cd412f8c9e04ba105c0f101f5081e03681e52765007e25f801e840312ec00f41f58aa6007a0f7c54b003d07ae25c801e83bf181400f41d1896a007a0e6c4b3003d072e257801e839312b400f41bf8956007a0dec445037d05e635181bc823b05e408e41c1879e07020e3c21703bd07160528fe882d3136c0b440cb8196119a004c4830011070e05294d4837f1a6c27f41bd888a08c20dcc1e103ca0b220dbc4e92a7d056e47880c880430b0c010815a8367001418c41b18eee4eeca0a917927260a8404e403da8ee00f44144169815618aca6440698d4e01a205fc1690fce005c0d28373033a1b2c1db9297107e02fc1b981a507ad02fe000946900e502a612680aa814302fc05440398dda1d4401c407180e202820d0c1ef034202aa0d5c01f0bda5174115419f803e1cfc24f822a82f7198432e85e10bc60e9a0bcc179039206cc89d4179a55606bc8b940a7813e1d1c00f8097019a)))) (q (q (ReplayFast.packedGroup 6 0x206c00180cb000a042c08280ff049e53fc364821b053655ac480862709b21dd4ac3875300ce01d405c89188027008c0d2806d00161a0c00180cb000a004c085810529fe1b2410d819d00e255ac145862912022462009c023034a01b4006935b1302002c38783150f2e109440d80030196001400980330ad628cc0b880210c52067416b8449015a0e92009c023034a01b4006935b1302002c21280030196007418a80050f0a00c4009856b146605c4314819d02320342009c00d0006007403687850062008c0058315000a005c04489930026586c8aa81090f4200ea011c00d00da0c543cb8003003a011401180590e8e00cc2de95bd09921b2c21195730dc209fc3f4939480b3008c036800d26b6260400584250006032c2b58a3302e218bc31480ab02320672019c00b0e8e45dc019882728121a9c0e8887927d500ceafd93eb039a072c9fe93d50ad205d2011c045001a000c00e831500da00cc0114045801a01b418a87971302002c3418003000a042c08280ff049e53fc364821b053655ac480862709b202acac3821500cd00ce065878508761e0c2de95bd09921b2c21186e1046a01640ef80e30c563cfa011c06d001a4d6c18a87971302002c21286831036008ca7f86c900660084317862905ae290c055811904561b2c11985ef020d00ce3a3917727fa07ac0e693d527d65604a4b4023801a01b418a87970006032c2b5810902061d1c67a8033070220fc608400d80da26043ac800b0e1e0c543cb84250006032c00e8005004615ac084810b0ad2040c67a84d90eea1d44006805b239e259c02280ab2b7a18ac0cf84c12aed011640d806f023a01142d3808080df069440d81b709d2306c074819f008a0df453a81bb2015016e00e800300da00344c0800500161c3c01185690eea1d4408181090ea602cc37684d919ea15ac3a3810b062a1e5c21286831036032c48c828b052a01bc0558091033a555c24e86a7090a00ac02d8826812304740439571010201d2043c3ab0122453c0da927680df01b40028569123226042b5811300161c3c3ba87510dda136408584250d06206c26495a907a6067c1fb83fb0d7a199c2d4857f027a064a011c02300da1a0c00180cb003a0014a7f80af010e2464145806e810f01b44c08005015e189c364868329fe0c543cb800b0006032c31485a30c56069c04340b9832e048a057c06d0d921a0ca7f800301960074a3480af12ce18a431580b9172a2dcc5c7821f171902e641f8ca51b16309469d8443024102be03682a90cb61b2434194ff003a008c4c0800b084a000c065811900df20fc037408f83ea4ff2037cca51a9236040a08d8a8047000c0028023107e3472011c06d1302002c38783150f2e1094341881b0006032c002935b004633d41028033021603fc12794ff0d92086c14d956b1202189c26c87752b0e1d4c033821500ea02ac48c8123020204ac39191d680cf132c3d093b9053a4e42019c06d062a1e5c4c0800b084a000c065801d000a004c230844900421d1c019856909b20a548ac8f53266a51040d6827f0542108c8bb4033821a0a9c1618eed22b10086212806d0026118422483f719ea2604005800301960c54002856b02e20434153862f0c520b0c0108eed06ce18f48ac401380da4d6c4c0800b0e1e1094341881b08ba004c2b58171021a18a4057802f80ea019c3ed401380da002c002899308ba4d6c4c0870f084a1a0c40d83150e8e00bc2b484d90eea1bb43a9875100ea102c48c91cf008a067cabb83090026003c19682972b7a278c01980aa808b1af42cd402f8e8e1174036898100161c3c2128683103653fc364810d015e1ec403a806702de012a011c06d26b62604005870f062a1e5c21286831036000c065800501fa041408482d7025253fc364802308ba01d4033840b0fb618a4315874707ae0e241c589e3007e01140c281f5044232b2011c12908c2112411180230e8e18c4115915880471b2c094862f0c520674521822b09a61e8408383ab2a560d7a00bc3cb0e8e02248b04003802e01b4931808f138a007418a800500063dc41a080b90c56008a001c01d005e005c047805d00da001441087770eca01bc40087bf00063d6c3e091cf01de02c2037c6790eca0aac80380b5017633d4648402f802e00146eb401780da498c047805d138a007418a8005005e02ac00b88370046343403781fc80471a0c21294ff01721e243148967220e008a05cc68308ae064448c406f9e9613d4064817902d607bc5198f64802f023c01780ab003a111402e806d138a00143548985002e0d0436380db03fa19a433f8837191e071c7ac80bb083254dc0968210805f01b4931808f062a0014317862b0e8e00bc354898506821134a1b806f0272568cad480350ef606c2017c06d24c618ac3128005106e00bc22495bd07a20a2c0fe8f651b263d64aae80b101ba323a017c06d24c618ac312862f011e017400e8315000a1d1c3cb80bf005e33e41e6822d21f206f2047c06d138a007418a80050d0251a4047847324c6086c49283bf0c5608243cb874701ca02fc1e68d0301721f94a0c80ef85161b2a05fc837017e0aac077811f0fca3a94ade8f64817f3754ade80be823f09e40778f4b2b7a3a6a072cd951a1e3d9c6eb8c911eb60164758828b016203761e0811e811f01b4492946900da1a044e2801d062a) (q (ReplayFast.packedGroup 6 0x1c4002822d18fe371c037c23f11c1016e0028071014201c4070800500b608fc177806e80d702ac03680130c5618940038069003e0164038806b18ea33c47928f2d05de3a4a035c0ab0026001c034801f109a016200fc06d0c4a18ac0ee862f0bf2000c035807700f6316c00f8c5480f700140018077068a089400183450cfa01ec03e8e791d863f2c3df8a8712d901f600183450cfa001403e8e7b02e61ddc3a392ae80fb15bc01b87bf05c901ee00188491dad01de1d4800500ae10e428b823f08b62474a12884d047e10e40378a2f00eb3cb44708dca80df36a44708e9280d701b4312862b0bf20ea4038822d00de01c4035406f80e2000c002834519b6301466282250cfa1fa43df881510d22092034c06d000e000c2aa83d48027000c0098213021200b2009c06d002602ac264806680ab473ca66405180e200140344013800609ec055800700ea01b4109810b00e2000c002805100f601bc3a386cb0016004c02a8077047e0a2408a863880f70f5421584c101d101be00280030156001c03a8213021601440374077a7864f94100916a80df000c3a386cb06ee004e00993ec80a321e424f81e909b201bc1ea404da2ea501c0e893e88093525c3d880a880631dec00287770006016423d8030807b002424f402da8be09ea00bcca90802337200ac13b2a1900461f89457061d001e0558011000e027c085810501fe01b43a38015005a076c0f0862b0e26005c093803a802f01b4a8680050eee1d1c0388003007a05b402d80170186302201ec0050eee01c400194410766481c11f8058805b042c1094015813e1d1c00181b3012e026c085810501fe01b4038868328be1b2c00a80cd03ee03eca4b8413005a0834088819b027a1f4c30a80a700a900b6389807b00910056036810b013e1d1c04b80050c561c4c00a813f0076257425284cd0db61b3200ac1e102161b2c082945f013e1d1c001809700e2525c106819b00aa08fc1d99440800f004403680ab00e2000c00280150c5e18ac0168747009a012c35f8007001e0e740f38147029a0144088801b001256848ac8039982a354c6a68d511a26126c697401b8222000c002877703f61dec02c9414800f02ac008806d002a18bc315804d0e8e01c4016804b0d7e001c033874700e200b40258103000606cc00280092b42006c05b91590d9604dc9f693d7039645ea00dd47710520fb41f8842b06360c3a004c6e70db6136401e400780da18bc3a380710c5600b402586bf000602640d9801b060601f417e81e70d96019c23f947108560024a3b8287000e04dc881401b80da18bc3a380710c5600b402586bf0d7a040c001809903660014041827b003201dc26c801b07f61014114401b8072006c00c84fb028901dea3b882907e610ac99f85c6809b01b405580150c5e1d1c00180990c560044002895d009a1af435f9497093e003c37386db0dca136413b803d026a456404e808a809b01b405580150c5e004454580ab00da004400a862f00060014a4b87b1093e006408680d901da09ea018d3d922fa07aca01402d891653342104015815607b400880710342046c0d1807d00fe00b43658014805b01b405581a1000a1a142aa804d029601d43a382b1005a4564084945f0eee1dec04e843f043200c49ec401580da07b403881a10236068c03e807f00ee0e74002831f021a15ac3a380151ea6456421a8eed06ca0d440e2835b00d3016404380a0802b1d1c0d0800500d2005421a836508b101a604281a0802b1d1c0018359022250e442a80471b11004603680ab00e2000c31281b30122023c2b5810b021207b40c08015002204bc1054015831618940d087470d4e0054a66809300d25254af4845880d31894034409389c617942f581aa8123000c05581b300da18943db809101fe0414085841303ee03ea048c7b7000606cc036862503da06840c5814d0b0603c40478109025e03ea047d40500d9021e11f805a810b16b422c408190f2012a03ac7fb00d901c600180850365019606f815100c901be1b081c280cf000c13d405b812608143b180c480b3000c0028345043a36cc3b0841700b9015e208840f040901161ed874722c1010e14580a504f500ee98092eb037e4bd2019c3cf0642064c1f6828c806307249f4402f8af24c02011c0210006176a010cbfd0006101a00ecc59006e3152005c00b2295004ea0681c927ad002e97581cb25e9000e0058849000500363a3808e8017002c001800503b2007400180cb001600340b2833b01aa056c133400d8016000c00e800d0f0a1e0c7a7400d8016003443d8002801b004c006401782c60f8a009c3150f2d00360058003019601b418a8005001a03ac02187470042040c07f86c927fa18ac31280a30586015a006c06d0016000c0658005002e042c07f800d004228cc00940218e8e0e0406a4017802e1d1c118401780da002c00180cb000a15ac519800d002703540b58338801b4a9c3d192b520860612005c06d062a206c3418425001626043cb870f001a4d6c0118013002e00cc0b880210c520b5c018808708ba00ba018c06d006615ac519801300460c543cb8003019600743c280f900620612019c0170026008c006806d062a1e5c341800301961d1c04491772272452c21d80f9044253fc0819124802f004c011806d001a4d6c4c0800b0e1e0c543cb84250d06) (ReplayFast.packedGroup 6 0x452c972810b0015003e42a800e80170f6400583da801f000c0ea400d9b063084651843900c5002e02194fe8013000400183c903aa0562003c07100060024003800900e2215418e400980120004002800b000205ac34f800900060014006800f10920d146da8c61083208f40098e4f12ce009476a4013847a05ac34f8609024204ac1e180c101ee0f8445388011e61003e00680031dc5003600485bb000201c4001883f088e09ec08b81430242063c05889671da1002e1e48057019d0026004800304f601b4002921f28be54d4ae9810910c21e24364400980e2000c0048007000601c400481570022011a004c00304f600040ab8027000600243f28447107e01cc3fb810e801300040368499024a1a1c0ab80031daa009c76486730ade3b8c027816b0d3e0024aa98105021202d434284290c12002c418800d0096124c2e58ecf0f2a25b2006c005004e189a005ced50ce63b8c09287b9288e25944a480948013055c0138071000600140048017008e210c659876319e500263ac806d0932049421480270d0a0004343947700b10006005800f001a01b4004862b008e003c006806d00160004340856908e60ec2007c06d0012002c315862f0002003c03680010d0215a400586c70d26004c00680090c5618bc23985f900e2000c00281431dc63b3476b8cdd1da209ec0f98819088e04543f2856f0cee17244b6897528da244446089c7106a02f429e946501ea39fa009c00d00da0024005862b0c5e0004340856908e617e400186c70d2602c40a18ee31d9a3b5c7688471022a1f942b78298801b000c038800d002321540be400f8ad2035c0698182801b215403680010d0215a400580090c5e11cc001800d0f2e004405e81f5107e4ff476c9579022a4f82006c06d00021a042b4800b001218bc2398003001a356c6a9821f1a9d003603680010ad2002c10d80050412002431787470d0211cc0018013002a07d4006800f0f0225740e08ed8802b000c008401380da0024005862f000215a410d800504121d1c0018307001e07d4008c83f1d9d003e2658207007d002e011883f0041002603693b30003000c002806d01560004004800b00260054109856b0216040c0d980190222003c008801d2ade006a00ec0412aee0132008c003036601b402c801112ba01042468715018e06a2008c44f00360104246801101d1006e5f5951d10f2514a007c44f001e525c02089590902014c0d08391003e013400d801c803f1c44b0482b8803b36c468981df26cd006e019801b26ce09a49a881d122a9006e6ab87631a9900660c681e90032003c02980412ade52549af87f328a500660c681e9089e0154020956f239e0584a38832701e65252009c013002b01b488986c88027004c03681330ff601b434281f900060ac40b380410212040cab788d303660fbc1f683f107ea0c3c9af951d00321a9c0bd8754802701b407f81050216026c04b88d3002a07dc01583f10165002e0018013021200b405580090026007c001806d03660ba431787470d7e040c084810b0c4a18ac0008373000a044400d913d007a002c01c804900a200ec0eb81dd005e456443088770a4e0074a2081ff039645e48bb81492261012602491f880a3088407388c304a9012689281cb23f900ee94c929f039644e2017c747031207748ac834328ce00bc10b8db0805f00bc019c0b10ec63912017c3c10501006e036862f0e8e006a00fc06d0c5e1d1c35f862b05620bac00d401380da02ac315862f0012000400f8013005e05a42448c970e2a49fc00d402f8156002400f806d0c4a00bc317808100da18bc3a3401b80da18ac312801a803f02ac0008009003e00bc036862f00661d1c025403380da1894315862f00e2000c2458489269e325c38a810d05860c1406383ad105609ea00fc06d003e1a14317862512ba00cc0f1942317d60eb2019c06d0c5e18944ae8beb0745007e036862f0c4a007c017c06d020a0784a86862501fe0014775829b00060444262862b0c5e1c4c3a38127007600bc0cc81bf237e080c92d4009800201b405580050aaa0c841e780090216027c04b805b0c5618940ed81e10e26064c019842b00921ddc3a3803b00a24fec9e981bf27d1016e04b810b020a03fc0368005019a07dc02d84130b0605fa02dc3cf064202cc07d83f907e241940e98fbe801302ac0008009079e01b40f6818d2872084c2b594a110f21d1c0204009815600041e7806d0aaa18bc315862529420c84001806d0e8e06cc04c80490096002c35f800900ce10aca4c90c31f36072c8574009800606cc2278321000a52dc0048777065201441ad4009838a00241a64049889e25744ec9532803f0014024401383ae0944a864007841e337a000c0ab000e004c034801f00de01b434181e50c4a18ac0ee862f00e2000c00283d500b610ac035807906ee000403a93d7256645ec11081eb241a040c9ff4075845a335401b93d680df01b4312862b03ba18bc1d48071000a044412c80750772210c6e68c8700de3cba03ac07108560964035806d000a016c34180790752210c03a807718a23a540378daa80ef05cc3f492b280eb08b46798cd1006e1fa49eb406b80da001482d8a530eea51e202dc62728f1007e03480ab000e004c03686250c560ea400f805900d6213402c8071000a038403b805b190a341411f807480ef))) (q (ReplayFast.packedGroup 4 0x2c0ae808d005248aa006c00507d601b2004c00500da1a9c00482630212554a005d1cf00d900260ca8005000201c400181170e8e00a49834005800201c4001806d0c46187400580050216042400480110026554c0068d56802701b4311861d001600140858109002215a4004805d00020694038800300da005c0c38d8307b60ac401b92dc8023002400081a500e2000c03680890022554ca2f83db0ef600d48b240118e8e022408b914a800b01b4002868129fd00260048000800b0004002800987960022002c00500da1a9c00081a500060f641ed80430d8d0016005806d0c3a188c00294c9192e4d3c030805c800b01b4311800500224b8496e81bf25ca2b7c96f4011800a01b4311914100224b82002c00b00da187431186a7000201c40018005002a004c082801900b9005600a805d020a00040388003000a0066032811728be1dda00ac001034a01c40018015022e006466e8ed100e600dc018859d22b606bc947401980e200040f7824319f1005e6ab8243194500560008071000601b4a84805e802745749cf81af03964a442ee93a6802307ac96e400f80060982005c06d0006002c13294fe801701b431187470002003c04488550026002c0d280710006042c08480452aa620fc008823d18c1004e1e58000801701b400081a50006) (q (ReplayFast.packedGroup 1 0xa002c8550007001c000800307423b5a000c06d0d4e001400086c50d06003a000c001000a084a000c00100e2000c0068117001200140d2806d0ad6) (ReplayFast.packedGroup 0 0x1400380010762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36672 : (runProg 6 (evenMask 217) (s36672,get4 s36672 0) p36672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u60 Z3053 60) 64),Z6204,(R u1 Z3 1)⟩,⟨Z671,Z4138,(R Z7146 u52 52),Z671⟩,⟨(R u93 Z1494 93),(R Z5057 u84 84),Z7808,(R u93 Z1494 93)⟩,⟨Z2246,Z5542,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z130 65),Z3373,Z6436,(R u65 Z130 65)⟩,⟨Z942,Z4379,Z7311,Z942⟩,⟨Z1736,(R Z5177 u127 127),Z1736,Z1736⟩,⟨(R u109 Z2357 109),(R Z5662 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z386 72),Z3570,(R Z6664 u52 52),(R u72 Z386 72)⟩,⟨(R u88 Z1178 88),(R Z4606 u120 120),(R (R Z7462 u52 52) u80 80),(R u88 Z1178 88)⟩,⟨Z1928,(R Z5297 u127 127),Z1928,Z1928⟩,⟨(R u49 Z2530 49),(R Z5770 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z542,Z3738,Z6879,Z542⟩,⟨Z1382,(R Z4936 u127 127),Z7586,Z1382⟩,⟨Z2136,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2136,Z2136⟩,⟨Z2795,(R Z5970 u80 80),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3158,(R Z6272 u52 52),(R u65 Z28 65)⟩,⟨Z729,Z4172,(R Z7188 u80 80),Z729⟩,⟨(R u93 Z1528 93),(R (R Z5084 u84 84) u120 120),Z7846,(R u93 Z1528 93)⟩,⟨Z2272,(R Z5564 u103 103),Z2272,Z2272⟩⟩,⟨⟨(R Z191 u84 84),Z3422,Z6520,(R Z191 u84 84)⟩,⟨Z997,Z4462,Z7366,Z997⟩,⟨(R Z1813 u103 103),(R Z5203 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2396 45),(R Z5692 u127 127),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R Z6716 u80 80),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R Z4644 u103 103),Z7492,(R u93 Z1281 93)⟩,⟨Z1962,(R Z5330 u84 84),Z1962,Z1962⟩,⟨(R u49 Z2588 49),Z5797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z563,Z3827,Z6950,Z563⟩,⟨Z1409,(R Z4971 u103 103),(R Z7691 u52 52),Z1409⟩,⟨Z2175,(R Z5435 u103 103),Z2175,Z2175⟩,⟨(R u64 Z2848 64),Z6012,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3270 60) 64),(R (R Z6328 u52 52) u80 80),(R u1 Z45 1)⟩,⟨Z781,Z4231,Z7216,Z781⟩,⟨(R u29 Z1566 29),Z5116,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2299 45),(R Z5597 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3467,Z6576,(R Z270 u8 8)⟩,⟨Z1114,(R Z4523 u103 103),(R Z7402 u80 80),Z1114⟩,⟨Z1840,Z5242,Z1840,Z1840⟩,⟨(R Z2482 u128 128),(R Z5717 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z491,Z3656,(R Z6782 u80 80),Z491⟩,⟨Z1328,(R Z4691 u127 127),Z7524,Z1328⟩,⟨Z1998,(R Z5354 u84 84),Z1998,Z1998⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5824 u103 103) u120 120),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z579,Z3880,Z7007,Z579⟩,⟨(R u60 Z1428 60),Z5007,Z7728,(R u60 Z1428 60)⟩,⟨Z2198,(R Z5480 u127 127),Z2198,Z2198⟩,⟨(R u60 Z2959 60),Z6072,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,Z6386,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4298 u84 84) u120 120),Z7268,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5147 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2324 109),(R Z5624 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z316,Z3527,Z6616,Z316⟩,⟨(R u88 Z1136 88),(R Z4560 u103 103),(R Z7436 u80 80),(R u88 Z1136 88)⟩,⟨Z1861,(R Z5269 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2509 113),(R Z5748 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z510,Z3708,(R Z6833 u52 52),Z510⟩,⟨Z1349,(R Z4730 u127 127),Z7542,Z1349⟩,⟨(R Z2055 u8 8),(R Z5375 u84 84),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2749,Z5855,Z2749,Z2749⟩⟩,⟨⟨Z606,Z4083,Z7085,Z606⟩,⟨(R u29 Z1473 29),(R Z5031 u103 103),Z7772,(R u29 Z1473 29)⟩,⟨Z2229,Z5521,Z2229,Z2229⟩,⟨(R u60 Z3000 60),Z6138,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u60 Z3059 60) 64),Z6216,(R u1 Z12 1)⟩,⟨Z688,Z4147,(R Z7159 u52 52),Z688⟩,⟨(R u93 Z1498 93),Z5064,(R Z7819 u52 52),(R u93 Z1498 93)⟩,⟨(R u60 Z2252 60),(R Z5547 u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z161,Z3380,Z6498,Z161⟩,⟨Z957,Z4399,Z7315,Z957⟩,⟨Z1759,(R Z5183 u120 120),Z1759,Z1759⟩,⟨(R u109 Z2361 109),Z5667,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3577,Z6676,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1184 88),Z4615,(R Z7470 u80 80),(R u88 Z1184 88)⟩,⟨Z1939,(R Z5303 u120 120),Z1939,Z1939⟩,⟨(R u113 Z2550 113),(R Z5775 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z546,Z3758,Z6906,Z546⟩,⟨Z1388,(R Z4941 u84 84),(R Z7606 u52 52),Z1388⟩,⟨Z2150,(R (R Z5404 u84 84) u120 120),Z2150,Z2150⟩,⟨Z2803,Z5986,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3205 u128 128),(R Z6293 u80 80),(R u65 Z32 65)⟩,⟨Z747,(R Z4187 u127 127),(R Z7193 u80 80),Z747⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2279,(R Z5571 u127 127),Z2279,Z2279⟩⟩,⟨⟨(R u1 Z207 1),Z3434,Z6536,(R u1 Z207 1)⟩,⟨(R Z1013 u52 52),Z4487,Z7375,(R Z1013 u52 52)⟩,⟨Z1818,Z5211,Z1818,Z1818⟩,⟨(R u109 Z2412 109),(R Z5698 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z469,Z3637,Z6748,Z469⟩,⟨(R u93 Z1293 93),Z4651,Z7499,(R u93 Z1293 93)⟩,⟨Z1971,(R (R Z5336 u84 84) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2602 113),Z5802,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z567,Z3856,Z6954,Z567⟩,⟨Z1413,Z4977,Z7701,Z1413⟩,⟨Z2180,Z5452,Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z6022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3275 60) 64),(R Z6341 u80 80),(R u65 Z65 65)⟩,⟨Z789,(R Z4239 u120 120),Z7238,Z789⟩,⟨(R u93 Z1580 93),Z5122,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2312 45),Z5603,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3472,Z6584,(R u72 Z277 72)⟩,⟨Z1120,Z4536,(R Z7407 u80 80),Z1120⟩,⟨Z1849,Z5252,Z1849,Z1849⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5724 u127 127),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z497,Z3675,(R Z6786 u80 80),Z497⟩,⟨Z1333,(R Z4696 u120 120),Z7528,Z1333⟩,⟨Z2030,(R (R Z5362 u84 84) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5831 u103 103) u127 127),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z583,Z3884,Z7032,Z583⟩,⟨(R u60 Z1432 60),Z5014,Z7739,(R u60 Z1432 60)⟩,⟨Z2210,(R Z5495 u120 120),Z2210,Z2210⟩,⟨Z2979,Z6084,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,Z6408,(R u1 Z102 1)⟩,⟨Z894,Z4332,Z7284,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,(R Z5639 u120 120),Z2329,Z2329⟩⟩,⟨⟨(R Z322 u8 8),Z3533,(R Z6632 u52 52),(R Z322 u8 8)⟩,⟨Z1148,(R Z4576 u120 120),(R Z7442 u80 80),Z1148⟩,⟨Z1865,(R Z5276 u127 127),Z1865,Z1865⟩,⟨(R u113 Z2513 113),Z5754,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z518,Z3715,Z6844,Z518⟩,⟨Z1355,(R Z4905 u84 84),Z7548,Z1355⟩,⟨(R u72 Z2071 72),(R Z5380 u84 84),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2768,(R Z5862 u127 127),Z2768,Z2768⟩⟩,⟨⟨(R Z613 u80 80),Z4099,(R Z7089 u52 52),(R Z613 u80 80)⟩,⟨(R u29 Z1481 29),Z5037,(R Z7782 u52 52),(R u29 Z1481 29)⟩,⟨Z2233,Z5526,Z2233,Z2233⟩,⟨(R u60 Z3009 60),Z6150,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3068 60),Z6228,(R u65 Z20 65)⟩,⟨Z696,Z4156,Z7164,Z696⟩,⟨(R u29 Z1503 29),(R Z5072 u127 127),Z7825,(R u29 Z1503 29)⟩,⟨Z2257,Z5553,Z2257,Z2257⟩⟩,⟨⟨Z165,Z3386,Z6506,Z165⟩,⟨Z979,(R Z4418 u127 127),Z7345,Z979⟩,⟨Z1763,(R (R Z5189 u120 120) u127 127),Z1763,Z1763⟩,⟨(R u109 Z2365 109),(R Z5676 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3591,Z6682,(R u1 Z408 1)⟩,⟨(R u88 Z1229 88),(R Z4625 u103 103),(R (R Z7476 u52 52) u80 80),(R u88 Z1229 88)⟩,⟨Z1946,(R Z5312 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2554 113),Z5781,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z551,Z3767,(R Z6932 u80 80),Z551⟩,⟨Z1394,(R Z4947 u84 84),(R Z7619 u52 52),Z1394⟩,⟨Z2157,(R (R Z5411 u84 84) u127 127),Z2157,Z2157⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z5996,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3209,(R Z6300 u80 80),(R u1 Z37 1)⟩,⟨Z768,Z4211,(R Z7200 u80 80),Z768⟩,⟨(R u93 Z1536 93),Z5104,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2289 u124 124),(R Z5577 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3455,(R Z6548 u52 52),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R Z4499 u120 120),(R Z7384 u52 52),(R u93 Z1070 93)⟩,⟨Z1823,Z5220,Z1823,Z1823⟩,⟨(R u64 Z2447 64),(R (R Z5704 u120 120) u127 127),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z478,Z3644,(R Z6758 u52 52),Z478⟩,⟨Z1309,Z4667,Z7515,Z1309⟩,⟨Z1975,(R Z5342 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2612 113),(R Z5807 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z571,Z3863,Z6966,Z571⟩,⟨Z1419,Z4985,(R Z7712 u52 52),Z1419⟩,⟨Z2184,Z5458,Z2184,Z2184⟩,⟨(R u113 Z2927 113),(R Z6044 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3279 64),Z6350,(R u65 Z69 65)⟩,⟨(R Z798 u8 8),(R Z4251 u127 127),Z7244,(R Z798 u8 8)⟩,⟨(R u93 Z1591 93),(R Z5137 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2316 109),Z5608,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3495,Z6594,(R u72 Z287 72)⟩,⟨(R u88 Z1125 88),Z4547,(R Z7414 u80 80),(R u88 Z1125 88)⟩,⟨Z1853,(R Z5257 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2493 49),(R Z5734 u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z501,Z3683,(R Z6791 u80 80),Z501⟩,⟨Z1341,(R Z4707 u127 127),(R Z7533 u52 52),Z1341⟩,⟨Z2035,(R Z5366 u84 84),Z2035,Z2035⟩,⟨(R u113 Z2713 113),(R Z5839 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z588,Z4051,(R Z7068 u80 80),Z588⟩,⟨Z1445,Z5019,Z7750,Z1445⟩,⟨Z2215,Z5501,Z2215,Z2215⟩,⟨Z2991,Z6102,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3341,Z6420,(R u65 Z116 65)⟩,⟨Z908,Z4343,(R Z7298 u80 80),Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2333 45),(R Z5648 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3542,Z6645,(R u72 Z329 72)⟩,⟨Z1167,(R Z4589 u103 103),(R Z7453 u80 80),Z1167⟩,⟨Z1869,Z5283,Z1869,Z1869⟩,⟨(R u113 Z2517 113),Z5759,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z528,Z3721,(R Z6863 u52 52),Z528⟩,⟨Z1359,(R Z4917 u120 120),(R Z7554 u52 52),Z1359⟩,⟨(R u45 Z2089 45),(R Z5384 u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2781 u120 120),(R (R Z5871 u120 120) u127 127),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z618,(R Z4107 u120 120),(R Z7101 u52 52),Z618⟩,⟨(R u93 Z1486 93),(R Z5043 u120 120),Z7788,(R u93 Z1486 93)⟩,⟨Z2238,(R Z5531 u127 127),Z2238,Z2238⟩,⟨Z3025,(R Z6174 u80 80),Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3121 29) 45),Z6256,(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z4162,Z7174,(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5079 u84 84),(R Z7838 u52 52),(R u29 Z1508 29)⟩,⟨(R u60 Z2262 60),(R Z5558 u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u72 Z174 72),Z3410,Z6514,(R u72 Z174 72)⟩,⟨(R Z986 u84 84),Z4442,(R Z7356 u52 52),(R Z986 u84 84)⟩,⟨Z1788,(R Z5197 u84 84),Z1788,Z1788⟩,⟨(R u45 Z2386 45),(R Z5682 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z429,Z3596,Z6693,Z429⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z4634 u103 103) u120 120),(R Z7481 u80 80),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1951,(R (R Z5323 u84 84) u120 120),Z1951,Z1951⟩,⟨(R u113 Z2558 113),(R Z5788 u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z559,Z3818,(R Z6944 u80 80),Z559⟩,⟨Z1403,(R Z4962 u120 120),Z7624,Z1403⟩,⟨Z2162,Z5418,Z2162,Z2162⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6004,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3266 64),(R Z6312 u80 80),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z4219,Z7207,(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2293 u124 124),(R (R Z5583 u120 120) u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z265,Z3462,Z6556,Z265⟩,⟨(R u93 Z1083 93),Z4515,Z7390,(R u93 Z1083 93)⟩,⟨Z1831,(R Z5227 u103 103),Z1831,Z1831⟩,⟨(R u64 Z2455 64),Z5711,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z485,Z3651,(R Z6773 u52 52),Z485⟩,⟨Z1321,(R Z4678 u120 120),Z7519,Z1321⟩,⟨Z1986,(R Z5350 u84 84),Z1986,Z1986⟩,⟨(R u113 Z2616 113),(R (R Z5813 u120 120) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z575,Z3875,Z6987,Z575⟩,⟨Z1424,Z4997,(R Z7719 u52 52),Z1424⟩,⟨Z2188,(R Z5469 u120 120),Z2188,Z2188⟩,⟨Z2946,Z6064,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z6374,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4270 u84 84),Z7255,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1625 64),Z5141,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2320 109),(R Z5613 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z298,Z3501,(R Z6608 u52 52),Z298⟩,⟨(R u88 Z1132 88),(R Z4552 u127 127),(R Z7419 u80 80),(R u88 Z1132 88)⟩,⟨Z1857,Z5261,Z1857,Z1857⟩,⟨(R u49 Z2505 49),(R Z5742 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z506,Z3690,(R Z6812 u52 52),Z506⟩,⟨Z1345,(R Z4716 u120 120),Z7537,Z1345⟩,⟨Z2044,(R Z5371 u84 84),Z2044,Z2044⟩,⟨Z2734,(R Z5848 u120 120),Z2734,Z2734⟩⟩,⟨⟨Z599,Z4056,(R Z7078 u80 80),Z599⟩,⟨(R (R Z1464 u84 84) u124 124),Z5027,Z7760,(R (R Z1464 u84 84) u124 124)⟩,⟨Z2222,(R Z5508 u127 127),Z2222,Z2222⟩,⟨(R Z2995 u124 124),Z6126,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R Z6428 u52 52),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R Z4356 u120 120),(R Z7305 u80 80),(R Z933 u84 84)⟩,⟨Z1729,(R (R Z5168 u103 103) u120 120),Z1729,Z1729⟩,⟨(R u45 Z2337 45),Z5654,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3563,(R Z6657 u52 52),(R Z352 u103 103)⟩,⟨(R Z1172 u24 24),Z4593,(R Z7457 u80 80),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5288 u103 103) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2522,(R (R Z5764 u103 103) u120 120),Z2522,Z2522⟩⟩,⟨⟨Z536,Z3729,(R Z6871 u52 52),Z536⟩,⟨Z1368,(R Z4929 u103 103),Z7562,Z1368⟩,⟨(R u109 Z2116 109),(R (R Z5389 u84 84) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z5962,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4118 u127 127),(R Z7131 u52 52),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5050 u127 127),Z7799,(R u93 Z1490 93)⟩,⟨Z2242,Z5535,Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),Z6196,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3055 60),(R Z6210 u52 52),(R u1 Z4 1)⟩,⟨Z682,Z4139,Z7148,Z682⟩,⟨(R u93 Z1495 93),Z5059,Z7809,(R u93 Z1495 93)⟩,⟨Z2249,(R Z5543 u103 103),Z2249,Z2249⟩⟩,⟨⟨Z139,Z3375,Z6440,Z139⟩,⟨Z943,Z4384,Z7312,Z943⟩,⟨Z1749,(R Z5179 u120 120),Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z5663,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3572,(R Z6666 u52 52),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1179 88),(R Z4607 u120 120),(R Z7464 u80 80),(R u88 Z1179 88)⟩,⟨Z1935,(R Z5299 u120 120),Z1935,Z1935⟩,⟨(R u49 Z2531 49),Z5772,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z543,Z3739,Z6887,Z543⟩,⟨Z1383,(R Z4938 u84 84),(R Z7591 u52 52),Z1383⟩,⟨Z2138,(R (R Z5399 u84 84) u120 120),Z2138,Z2138⟩,⟨Z2796,Z5974,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3169 64),Z6274,(R u65 Z29 65)⟩,⟨Z732,(R Z4175 u120 120),(R Z7189 u80 80),Z732⟩,⟨(R u93 Z1529 93),(R Z5086 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,(R (R Z5565 u103 103) u127 127),Z2273,Z2273⟩⟩,⟨⟨Z194,Z3427,Z6524,Z194⟩,⟨Z1003,(R Z4467 u127 127),Z7368,Z1003⟩,⟨(R Z1814 u103 103),(R (R Z5204 u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2397 45),Z5693,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z455,Z3632,(R Z6725 u52 52),Z455⟩,⟨(R u93 Z1286 93),(R (R Z4646 u103 103) u127 127),Z7493,(R u93 Z1286 93)⟩,⟨Z1963,(R (R Z5332 u84 84) u103 103),Z1963,Z1963⟩,⟨(R u49 Z2589 49),(R Z5798 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z564,Z3829,Z6951,Z564⟩,⟨Z1410,Z4973,Z7692,Z1410⟩,⟨Z2176,(R Z5439 u120 120),Z2176,Z2176⟩,⟨(R u64 Z2854 64),Z6014,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u60 Z3271 60) 64),(R Z6330 u80 80),(R u65 Z62 65)⟩,⟨Z783,Z4234,Z7220,Z783⟩,⟨(R u29 Z1567 29),Z5117,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2302 45),Z5598,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3469,(R Z6578 u52 52),(R Z273 u8 8)⟩,⟨(R Z1116 u24 24),(R Z4524 u103 103),(R Z7403 u80 80),(R Z1116 u24 24)⟩,⟨Z1846,(R Z5243 u120 120),Z1846,Z1846⟩,⟨(R Z2483 u80 80),Z5718,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z492,Z3671,(R Z6783 u80 80),Z492⟩,⟨Z1329,(R Z4692 u127 127),(R Z7525 u52 52),Z1329⟩,⟨Z1999,(R Z5357 u84 84),Z1999,Z1999⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z5827 u103 103) u127 127),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z580,Z3881,(R Z7010 u52 52),Z580⟩,⟨(R u60 Z1429 60),(R Z5008 u120 120),(R Z7735 u52 52),(R u60 Z1429 60)⟩,⟨Z2199,(R (R Z5484 u103 103) u120 120),Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R Z6078 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,Z6387,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4306 u84 84),(R Z7272 u52 52),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2325 109),(R (R Z5628 u103 103) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z317,Z3528,Z6620,Z317⟩,⟨(R u88 Z1137 88),Z4567,(R Z7437 u80 80),(R u88 Z1137 88)⟩,⟨Z1862,Z5272,Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R (R Z5749 u120 120) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z511,Z3710,Z6835,Z511⟩,⟨Z1352,(R Z4731 u127 127),Z7543,Z1352⟩,⟨(R Z2056 u8 8),(R Z5376 u84 84),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2750,(R Z5856 u127 127),Z2750,Z2750⟩⟩,⟨⟨Z607,Z4084,Z7086,Z607⟩,⟨(R u29 Z1474 29),(R (R Z5032 u103 103) u120 120),Z7774,(R u29 Z1474 29)⟩,⟨Z2230,Z5522,Z2230,Z2230⟩,⟨(R u60 Z3002 60),Z6140,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z3062 60),Z6218,(R u1 Z15 1)⟩,⟨Z693,Z4148,(R Z7160 u52 52),Z693⟩,⟨(R u93 Z1499 93),(R Z5065 u103 103),(R Z7820 u52 52),(R u93 Z1499 93)⟩,⟨(R u60 Z2254 60),Z5549,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R Z162 u8 8),Z3382,Z6500,(R Z162 u8 8)⟩,⟨Z959,Z4404,Z7316,Z959⟩,⟨Z1760,Z5185,Z1760,Z1760⟩,⟨(R u109 Z2362 109),(R Z5668 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3578,Z6678,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1187,Z4616,(R Z7472 u80 80),Z1187⟩,⟨Z1940,(R Z5306 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2551 113),Z5777,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z547,Z3759,(R Z6911 u52 52),Z547⟩,⟨Z1389,(R Z4942 u84 84),Z7608,Z1389⟩,⟨Z2151,(R (R Z5407 u84 84) u127 127),Z2151,Z2151⟩,⟨Z2807,Z5988,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3206 u128 128),(R Z6294 u80 80),(R u65 Z34 65)⟩,⟨Z748,Z4203,(R Z7195 u80 80),Z748⟩,⟨(R u93 Z1533 93),Z5097,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2281,(R Z5573 u120 120),Z2281,Z2281⟩⟩,⟨⟨(R u65 Z221 65),Z3451,Z6540,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4492,Z7379,(R u29 Z1044 29)⟩,⟨Z1819,Z5213,Z1819,Z1819⟩,⟨(R u109 Z2421 109),Z5700,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z471,Z3639,(R Z6749 u80 80),Z471⟩,⟨(R u93 Z1299 93),Z4656,Z7512,(R u93 Z1299 93)⟩,⟨Z1972,(R (R Z5339 u84 84) u127 127),Z1972,Z1972⟩,⟨(R u113 Z2603 113),(R Z5803 u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z568,Z3858,Z6955,Z568⟩,⟨Z1415,(R Z4978 u127 127),(R Z7706 u52 52),Z1415⟩,⟨Z2181,(R Z5453 u127 127),Z2181,Z2181⟩,⟨(R u49 Z2901 49),Z6024,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3276 60) 64),(R Z6342 u80 80),(R u65 Z66 65)⟩,⟨Z790,(R Z4240 u120 120),Z7241,Z790⟩,⟨(R u93 Z1581 93),(R Z5123 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),(R Z5604 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3489,Z6586,(R u72 Z284 72)⟩,⟨(R Z1121 u24 24),(R Z4538 u120 120),(R Z7408 u80 80),(R Z1121 u24 24)⟩,⟨Z1850,Z5253,Z1850,Z1850⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5725 u103 103),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z498,Z3677,(R (R Z6787 u52 52) u80 80),Z498⟩,⟨Z1335,Z4702,Z7529,Z1335⟩,⟨Z2031,(R Z5363 u84 84),Z2031,Z2031⟩,⟨Z2681,(R (R Z5833 u103 103) u120 120),Z2681,Z2681⟩⟩,⟨⟨Z584,Z3885,Z7039,Z584⟩,⟨(R u60 Z1433 60),Z5015,(R Z7742 u52 52),(R u60 Z1433 60)⟩,⟨Z2211,Z5497,Z2211,Z2211⟩,⟨Z2982,Z6086,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3335,Z6412,(R u1 Z103 1)⟩,⟨Z904,Z4334,Z7285,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5153 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R Z5643 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3536,Z6634,(R Z323 u8 8)⟩,⟨Z1160,Z4583,(R (R Z7447 u52 52) u80 80),Z1160⟩,⟨Z1866,(R Z5277 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2514 113),Z5755,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z519,Z3716,(R Z6850 u52 52),Z519⟩,⟨Z1356,Z4911,Z7550,Z1356⟩,⟨(R u72 Z2074 72),(R (R Z5381 u84 84) u127 127),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2769,(R Z5864 u120 120),Z2769,Z2769⟩⟩,⟨⟨(R Z614 u80 80),Z4102,Z7091,(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5038 u120 120),(R Z7783 u52 52),(R u29 Z1483 29)⟩,⟨Z2235,Z5527,Z2235,Z2235⟩,⟨Z3012,Z6154,Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3071 60) 64),(R Z6234 u80 80),(R u65 Z21 65)⟩,⟨Z714,(R Z4158 u103 103),Z7165,Z714⟩,⟨(R u29 Z1505 29),(R Z5075 u84 84),(R Z7833 u52 52),(R u29 Z1505 29)⟩,⟨(R u60 Z2258 60),Z5554,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z166 u8 8),Z3390,Z6508,(R Z166 u8 8)⟩,⟨(R Z983 u84 84),(R Z4419 u127 127),(R Z7347 u52 52),(R Z983 u84 84)⟩,⟨Z1765,(R Z5192 u127 127),Z1765,Z1765⟩,⟨Z2382,Z5678,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z415 1),Z3593,Z6683,(R u1 Z415 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z4627 u103 103),(R (R Z7477 u52 52) u80 80),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1947,(R Z5316 u84 84),Z1947,Z1947⟩,⟨(R u113 Z2555 113),(R Z5782 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z555,Z3773,(R Z6937 u80 80),Z555⟩,⟨Z1395,(R (R Z4948 u84 84) u120 120),(R Z7620 u52 52),Z1395⟩,⟨Z2158,(R (R Z5413 u84 84) u120 120),Z2158,Z2158⟩,⟨(R (R Z2835 u120 120) u127 127),Z5998,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3216 64),(R Z6306 u80 80),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4212,Z7202,(R Z771 u80 80)⟩,⟨Z1553,Z5106,Z1553,Z1553⟩,⟨Z2290,Z5579,Z2290,Z2290⟩⟩,⟨⟨Z244,Z3456,Z6550,Z244⟩,⟨(R u93 Z1076 93),(R Z4510 u127 127),(R Z7386 u52 52),(R u93 Z1076 93)⟩,⟨Z1825,(R Z5221 u127 127),Z1825,Z1825⟩,⟨(R u64 Z2452 64),Z5708,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z481,Z3645,(R Z6764 u80 80),Z481⟩,⟨Z1315,Z4668,(R Z7516 u52 52),Z1315⟩,⟨Z1976,(R Z5343 u84 84),Z1976,Z1976⟩,⟨(R u113 Z2613 113),Z5809,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z572,Z3866,Z6982,Z572⟩,⟨(R u60 Z1420 60),Z4986,Z7713,(R u60 Z1420 60)⟩,⟨Z2185,(R Z5460 u120 120),Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6046,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3281 60) 64),Z6358,(R u65 Z70 65)⟩,⟨(R Z799 u8 8),(R Z4258 u84 84),Z7245,(R Z799 u8 8)⟩,⟨(R u93 Z1593 93),Z5138,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2317 109),(R Z5609 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3496,Z6596,(R u72 Z288 72)⟩,⟨Z1127,(R Z4549 u127 127),(R Z7415 u80 80),Z1127⟩,⟨Z1854,Z5258,Z1854,Z1854⟩,⟨(R u49 Z2494 49),Z5736,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z502,Z3684,Z6798,Z502⟩,⟨Z1342,(R Z4708 u127 127),Z7534,Z1342⟩,⟨Z2036,(R Z5367 u84 84),Z2036,Z2036⟩,⟨(R u113 Z2714 113),(R Z5842 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,Z4052,(R Z7073 u80 80),Z593⟩,⟨Z1451,(R Z5020 u127 127),(R Z7754 u52 52),Z1451⟩,⟨Z2217,(R Z5502 u127 127),Z2217,Z2217⟩,⟨Z2992,Z6106,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z6422,(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z4347,(R Z7300 u80 80),(R Z930 u84 84)⟩,⟨Z1712,(R Z5161 u120 120),Z1712,Z1712⟩,⟨(R u45 Z2334 45),(R (R Z5649 u120 120) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3543,Z6648,(R u72 Z331 72)⟩,⟨(R Z1169 u24 24),(R Z4590 u103 103),(R Z7454 u80 80),(R Z1169 u24 24)⟩,⟨Z1870,(R Z5284 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2518 113),(R Z5760 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z531,Z3722,Z6865,Z531⟩,⟨Z1360,(R Z4921 u84 84),(R Z7555 u52 52),Z1360⟩,⟨(R u45 Z2090 45),(R Z5385 u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2782 u120 120),Z5935,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4108 u120 120),Z7103,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5046 u127 127),Z7789,(R u93 Z1487 93)⟩,⟨Z2239,Z5532,Z2239,Z2239⟩,⟨Z3045,Z6190,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3141 93) 109),Z6258,(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z4163,Z7177,(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5080 u84 84) u103 103),(R Z7840 u52 52),(R u29 Z1509 29)⟩,⟨Z2264,(R Z5560 u103 103),Z2264,Z2264⟩⟩,⟨⟨(R u72 Z178 72),Z3413,Z6516,(R u72 Z178 72)⟩,⟨Z988,Z4443,Z7358,Z988⟩,⟨Z1789,(R Z5198 u84 84),Z1789,Z1789⟩,⟨(R u45 Z2393 45),(R (R Z5683 u103 103) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z6694,(R u65 Z434 65)⟩,⟨Z1254,(R (R Z4635 u103 103) u120 120),(R Z7484 u80 80),Z1254⟩,⟨Z1953,(R Z5325 u84 84),Z1953,Z1953⟩,⟨Z2575,(R (R Z5792 u103 103) u120 120),Z2575,Z2575⟩⟩,⟨⟨Z560,Z3823,Z6946,Z560⟩,⟨Z1406,Z4964,Z7625,Z1406⟩,⟨Z2165,(R Z5423 u103 103),Z2165,Z2165⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6006 u52 52),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3267 64),(R Z6314 u80 80),(R u1 Z42 1)⟩,⟨Z776,(R Z4222 u103 103),Z7208,Z776⟩,⟨(R u29 Z1557 29),(R Z5111 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2294 u124 124),(R Z5586 u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z267,Z3463,Z6560,Z267⟩,⟨Z1091,Z4516,(R Z7398 u80 80),Z1091⟩,⟨Z1833,(R Z5231 u120 120),Z1833,Z1833⟩,⟨Z2457,(R Z5713 u120 120),Z2457,Z2457⟩⟩,⟨⟨Z486,Z3652,Z6775,Z486⟩,⟨Z1322,(R Z4679 u120 120),Z7520,Z1322⟩,⟨Z1987,(R (R Z5351 u84 84) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2617 113),(R Z5816 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z576,Z3876,Z6988,Z576⟩,⟨Z1425,(R Z4998 u120 120),(R Z7720 u52 52),Z1425⟩,⟨Z2189,(R Z5472 u127 127),Z2189,Z2189⟩,⟨(R u60 Z2947 60),Z6066,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R Z6378 u52 52),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4277 u84 84),(R Z7259 u52 52),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u24 24),Z5142,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2321 109),Z5615,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z300,Z3505,Z6610,Z300⟩,⟨(R u88 Z1133 88),Z4555,(R Z7421 u80 80),(R u88 Z1133 88)⟩,⟨Z1858,Z5262,Z1858,Z1858⟩,⟨(R u113 Z2506 113),(R Z5743 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z507,Z3691,Z6829,Z507⟩,⟨Z1346,(R (R Z4718 u120 120) u127 127),Z7539,Z1346⟩,⟨Z2047,(R (R Z5372 u84 84) u127 127),Z2047,Z2047⟩,⟨Z2736,(R (R Z5849 u120 120) u127 127),Z2736,Z2736⟩⟩,⟨⟨Z600,Z4071,(R Z7080 u80 80),Z600⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5028 u127 127),Z7761,(R (R Z1465 u84 84) u124 124)⟩,⟨Z2223,Z5516,Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z6132,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z6430,(R u65 Z127 65)⟩,⟨Z934,Z4362,Z7307,Z934⟩,⟨Z1733,Z5172,Z1733,Z1733⟩,⟨(R u45 Z2338 45),Z5656,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z380 72),Z3564,(R Z6658 u52 52),(R u72 Z380 72)⟩,⟨(R Z1173 u24 24),Z4595,(R Z7458 u80 80),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5291 u103 103) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2527 49),(R Z5766 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z537,Z3733,(R Z6872 u52 52),Z537⟩,⟨Z1369,Z4931,Z7580,Z1369⟩,⟨(R u109 Z2121 109),(R (R Z5391 u84 84) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2786 u120 120),Z5964,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4119 u127 127),Z7133,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5052 u120 120),(R Z7803 u52 52),(R u93 Z1491 93)⟩,⟨Z2243,Z5536,Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z6198,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3056 60),(R Z6212 u52 52),(R u1 Z5 1)⟩,⟨Z684,Z4143,Z7154,Z684⟩,⟨(R u93 Z1496 93),Z5062,Z7810,(R u93 Z1496 93)⟩,⟨(R u60 Z2250 60),Z5545,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z141,Z3376,Z6442,Z141⟩,⟨Z953,(R Z4390 u103 103),Z7313,Z953⟩,⟨Z1756,Z5181,Z1756,Z1756⟩,⟨(R u109 Z2359 109),(R Z5664 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3574,(R Z6668 u52 52),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 Z1180 88),(R Z4608 u120 120),(R Z7466 u80 80),(R u88 Z1180 88)⟩,⟨Z1936,Z5301,Z1936,Z1936⟩,⟨(R u49 Z2532 49),(R Z5773 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z544,Z3741,(R Z6895 u52 52),Z544⟩,⟨Z1384,(R Z4939 u84 84),Z7592,Z1384⟩,⟨Z2144,(R Z5401 u84 84),Z2144,Z2144⟩,⟨Z2797,Z5978,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3183,Z6278,(R u65 Z30 65)⟩,⟨Z741,(R Z4176 u120 120),(R Z7191 u80 80),Z741⟩,⟨(R u93 Z1530 93),(R (R Z5087 u84 84) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2275,(R Z5568 u120 120),Z2275,Z2275⟩⟩,⟨⟨(R u1 Z195 1),Z3432,Z6528,(R u1 Z195 1)⟩,⟨(R Z1010 u24 24),Z4471,(R Z7371 u52 52),(R Z1010 u24 24)⟩,⟨Z1815,(R (R Z5207 u84 84) u127 127),Z1815,Z1815⟩,⟨(R u45 Z2398 45),(R Z5694 u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z459,Z3633,(R Z6742 u52 52),Z459⟩,⟨(R u93 Z1287 93),(R (R Z4647 u103 103) u127 127),Z7494,(R u93 Z1287 93)⟩,⟨Z1966,(R Z5334 u84 84),Z1966,Z1966⟩,⟨(R u49 Z2590 49),Z5800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z565,Z3830,Z6952,Z565⟩,⟨Z1411,Z4974,Z7693,Z1411⟩,⟨Z2177,Z5448,Z2177,Z2177⟩,⟨(R (R Z2863 u24 24) u52 52),Z6016,(R (R Z2863 u24 24) u52 52),(R (R Z2863 u24 24) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3272 64),(R Z6334 u80 80),(R u65 Z63 65)⟩,⟨Z784,Z4236,(R Z7221 u52 52),Z784⟩,⟨(R u29 Z1568 29),(R Z5119 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2306 45),Z5599,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3470,(R Z6580 u52 52),(R u72 Z275 72)⟩,⟨(R Z1117 u24 24),Z4527,(R Z7404 u80 80),(R Z1117 u24 24)⟩,⟨Z1847,Z5247,Z1847,Z1847⟩,⟨(R (R Z2484 u80 80) u128 128),Z5719,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z495,Z3672,(R Z6784 u80 80),Z495⟩,⟨Z1330,(R Z4694 u120 120),Z7526,Z1330⟩,⟨Z2001,(R Z5358 u84 84),Z2001,Z2001⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z5828 u103 103) u120 120),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z581,Z3882,(R Z7022 u52 52),Z581⟩,⟨Z1430,(R Z5011 u127 127),Z7737,Z1430⟩,⟨Z2205,(R Z5490 u120 120),Z2205,Z2205⟩,⟨Z2965,(R Z6080 u52 52),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,Z6394,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4310 u84 84) u127 127),Z7274,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5149 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z5631 u103 103) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z320,Z3530,Z6624,Z320⟩,⟨Z1140,Z4568,(R (R Z7438 u52 52) u80 80),Z1140⟩,⟨Z1863,(R Z5273 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R Z5752 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z512,Z3712,Z6836,Z512⟩,⟨Z1353,(R Z4732 u127 127),Z7544,Z1353⟩,⟨Z2067,(R Z5377 u84 84),Z2067,Z2067⟩,⟨Z2754,(R Z5858 u120 120),Z2754,Z2754⟩⟩,⟨⟨Z611,Z4087,Z7087,Z611⟩,⟨(R u29 Z1476 29),(R (R Z5035 u103 103) u127 127),(R Z7776 u52 52),(R u29 Z1476 29)⟩,⟨Z2231,Z5523,Z2231,Z2231⟩,⟨(R u60 Z3005 60),(R Z6146 u52 52),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3064 60) 64),Z6220,(R u1 Z18 1)⟩,⟨Z694,Z4151,(R Z7161 u52 52),Z694⟩,⟨Z1500,Z5068,(R Z7821 u52 52),Z1500⟩,⟨Z2255,(R Z5550 u127 127),Z2255,Z2255⟩⟩,⟨⟨(R Z163 u8 8),Z3384,Z6502,(R Z163 u8 8)⟩,⟨Z960,(R Z4406 u120 120),Z7317,Z960⟩,⟨Z1761,(R Z5186 u127 127),Z1761,Z1761⟩,⟨(R u109 Z2363 109),(R Z5671 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3579,Z6680,(R (R u72 Z401 72) u80 80)⟩,⟨Z1193,(R Z4619 u127 127),(R (R Z7474 u52 52) u80 80),Z1193⟩,⟨Z1943,(R Z5308 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2552 113),(R Z5778 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z548,Z3763,Z6915,Z548⟩,⟨Z1391,(R (R Z4944 u84 84) u103 103),(R Z7612 u52 52),Z1391⟩,⟨Z2152,(R (R Z5408 u84 84) u120 120),Z2152,Z2152⟩,⟨Z2809,Z5990,Z2809,Z2809⟩⟩⟩,⟨⟨⟨Z35,(R Z3207 u128 128),(R Z6295 u80 80),Z35⟩,⟨Z750,Z4207,(R (R Z7196 u52 52) u80 80),Z750⟩,⟨(R u93 Z1534 93),(R Z5098 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2283,Z5575,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z226 65),Z3452,Z6544,(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),Z4496,Z7381,(R u29 Z1056 29)⟩,⟨Z1820,(R Z5214 u103 103),Z1820,Z1820⟩,⟨Z2435,(R Z5701 u127 127),Z2435,Z2435⟩⟩,⟨⟨Z472,Z3641,Z6753,Z472⟩,⟨Z1304,(R Z4659 u120 120),Z7513,Z1304⟩,⟨Z1973,(R Z5340 u84 84),Z1973,Z1973⟩,⟨(R u113 Z2604 113),Z5805,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z569,Z3860,Z6957,Z569⟩,⟨Z1416,Z4980,Z7707,Z1416⟩,⟨Z2182,Z5455,Z2182,Z2182⟩,⟨(R u49 Z2902 49),Z6036,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3277 60) 64),(R Z6343 u80 80),(R u65 Z67 65)⟩,⟨Z793,Z4247,(R Z7242 u52 52),Z793⟩,⟨(R u93 Z1582 93),Z5132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),Z5606,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3491,Z6588,(R u72 Z285 72)⟩,⟨(R u88 Z1122 88),(R Z4539 u120 120),(R Z7409 u80 80),(R u88 Z1122 88)⟩,⟨Z1851,(R Z5254 u120 120),Z1851,Z1851⟩,⟨(R u49 Z2490 49),(R (R Z5728 u103 103) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z499,Z3680,(R Z6788 u80 80),Z499⟩,⟨Z1336,Z4704,Z7531,Z1336⟩,⟨Z2032,(R Z5364 u84 84),Z2032,Z2032⟩,⟨(R u49 Z2682 49),(R (R (R Z5834 u103 103) u120 120) u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z585,Z3886,(R Z7047 u52 52),Z585⟩,⟨Z1440,Z5016,Z7744,Z1440⟩,⟨Z2212,(R Z5498 u127 127),Z2212,Z2212⟩,⟨Z2989,Z6088,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3337,Z6416,(R u1 Z104 1)⟩,⟨Z906,Z4336,(R Z7293 u80 80),Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5156 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),Z5645,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3538,Z6640,(R Z325 u8 8)⟩,⟨Z1165,(R Z4587 u127 127),(R Z7449 u80 80),Z1165⟩,⟨Z1867,Z5280,Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z5756,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z522,Z3718,(R Z6857 u52 52),Z522⟩,⟨Z1357,(R Z4913 u103 103),(R Z7552 u52 52),Z1357⟩,⟨Z2083,(R (R Z5382 u84 84) u103 103),Z2083,Z2083⟩,⟨Z2778,(R (R Z5865 u120 120) u127 127),Z2778,Z2778⟩⟩,⟨⟨(R Z616 u80 80),Z4104,Z7092,(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5041 u127 127),(R Z7785 u52 52),(R u93 Z1484 93)⟩,⟨Z2236,(R Z5528 u120 120),Z2236,Z2236⟩,⟨Z3015,Z6156,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 (R Z3076 u52 52) 60),Z6242,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),(R Z4159 u103 103),Z7168,(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5077 u84 84),(R Z7834 u52 52),(R u29 Z1506 29)⟩,⟨(R u60 Z2259 60),(R Z5555 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z167 u8 8),Z3405,(R Z6510 u52 52),(R Z167 u8 8)⟩,⟨(R Z984 u84 84),Z4427,Z7349,(R Z984 u84 84)⟩,⟨Z1770,(R Z5194 u84 84),Z1770,Z1770⟩,⟨(R u45 Z2383 45),(R Z5679 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z420 1),Z3594,Z6684,(R u1 Z420 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4632 u103 103),(R Z7479 u80 80),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1948,(R Z5317 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2556 113),(R Z5784 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z556,Z3813,(R (R Z6940 u52 52) u80 80),Z556⟩,⟨Z1396,(R (R Z4951 u84 84) u127 127),(R Z7621 u52 52),Z1396⟩,⟨Z2159,(R (R (R Z5414 u84 84) u120 120) u127 127),Z2159,Z2159⟩,⟨(R (R Z2836 u103 103) u120 120),Z6000,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R Z6309 u80 80),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4215,Z7205,(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5107 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2291 u124 124),(R Z5580 u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z247,Z3458,Z6552,Z247⟩,⟨(R u93 Z1077 93),(R Z4511 u127 127),Z7388,(R u93 Z1077 93)⟩,⟨Z1827,Z5224,Z1827,Z1827⟩,⟨Z2453,(R Z5709 u103 103),Z2453,Z2453⟩⟩,⟨⟨Z482,Z3647,Z6768,Z482⟩,⟨Z1316,(R Z4671 u127 127),Z7517,Z1316⟩,⟨Z1983,(R Z5345 u84 84),Z1983,Z1983⟩,⟨(R u113 Z2614 113),(R Z5810 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z573,Z3868,Z6984,Z573⟩,⟨(R u60 Z1422 60),(R Z4987 u120 120),Z7714,(R u60 Z1422 60)⟩,⟨Z2186,(R Z5463 u127 127),Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z6058,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3282 60) 64),Z6370,(R u65 Z71 65)⟩,⟨(R Z802 u8 8),(R Z4260 u84 84),(R Z7251 u52 52),(R Z802 u8 8)⟩,⟨(R Z1604 u127 127),Z5139,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2318 109),Z5610,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3498,Z6604,(R u72 Z289 72)⟩,⟨Z1128,(R Z4550 u127 127),(R Z7416 u80 80),Z1128⟩,⟨Z1855,Z5259,Z1855,Z1855⟩,⟨(R u49 Z2497 49),(R Z5737 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z503,Z3688,(R Z6800 u52 52),Z503⟩,⟨Z1343,(R Z4714 u120 120),Z7535,Z1343⟩,⟨Z2041,(R Z5368 u84 84),Z2041,Z2041⟩,⟨(R u113 Z2719 113),(R Z5843 u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,Z4054,(R Z7075 u80 80),Z594⟩,⟨(R (R Z1461 u84 84) u124 124),Z5024,(R Z7755 u52 52),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2219,(R Z5504 u120 120),Z2219,Z2219⟩,⟨(R Z2993 u124 124),(R Z6110 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z6424,(R u65 Z118 65)⟩,⟨(R Z931 u84 84),Z4352,(R (R Z7301 u52 52) u80 80),(R Z931 u84 84)⟩,⟨Z1723,Z5163,Z1723,Z1723⟩,⟨(R u45 Z2335 45),(R Z5652 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3560,(R Z6654 u52 52),(R u72 Z332 72)⟩,⟨(R Z1170 u24 24),(R Z4591 u103 103),(R (R Z7455 u52 52) u80 80),(R Z1170 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5286 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2519 113),(R Z5762 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z533,Z3724,(R Z6869 u52 52),Z533⟩,⟨Z1362,Z4925,Z7557,Z1362⟩,⟨(R u109 Z2110 109),(R (R Z5386 u84 84) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2783 u120 120),Z5954,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4114,(R Z7122 u52 52),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5047 u120 120),Z7792,(R u93 Z1488 93)⟩,⟨Z2240,Z5533,Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),Z6192,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3150 93) 109),Z6264,(R u65 Z26 65)⟩,⟨Z722,Z4167,Z7181,Z722⟩,⟨(R u29 Z1510 29),(R Z5081 u84 84),Z7843,(R u29 Z1510 29)⟩,⟨Z2269,(R Z5561 u103 103),Z2269,Z2269⟩⟩,⟨⟨(R u72 Z180 72),Z3415,Z6517,(R u72 Z180 72)⟩,⟨Z991,Z4452,Z7359,Z991⟩,⟨Z1791,(R Z5199 u84 84),Z1791,Z1791⟩,⟨(R u45 Z2394 45),(R (R Z5686 u103 103) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,Z6696,(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z4636 u103 103) u120 120),(R Z7486 u80 80),(R u29 Z1255 29)⟩,⟨Z1956,(R (R Z5326 u84 84) u127 127),Z1956,Z1956⟩,⟨(R u49 Z2586 49),(R Z5794 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z561,Z3824,Z6948,Z561⟩,⟨Z1407,(R Z4965 u127 127),Z7628,Z1407⟩,⟨Z2171,(R Z5427 u120 120),Z2171,Z2171⟩,⟨(R u64 Z2842 64),(R Z6008 u52 52),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3268 64),(R Z6318 u80 80),(R u1 Z43 1)⟩,⟨Z778,(R Z4223 u103 103),(R Z7209 u52 52),Z778⟩,⟨(R u29 Z1564 29),Z5113,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2297 45),Z5593,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3464,Z6562,(R Z268 u8 8)⟩,⟨Z1095,Z4519,(R Z7400 u80 80),Z1095⟩,⟨Z1836,(R Z5234 u127 127),Z1836,Z1836⟩,⟨Z2466,Z5715,Z2466,Z2466⟩⟩,⟨⟨Z488,Z3653,(R Z6779 u80 80),Z488⟩,⟨Z1323,Z4687,Z7522,Z1323⟩,⟨Z1993,(R Z5352 u84 84),Z1993,Z1993⟩,⟨Z2626,(R (R Z5819 u103 103) u120 120),Z2626,Z2626⟩⟩,⟨⟨Z577,Z3877,(R Z6995 u52 52),Z577⟩,⟨(R u60 Z1426 60),(R Z5001 u127 127),(R Z7721 u52 52),(R u60 Z1426 60)⟩,⟨Z2191,Z5476,Z2191,Z2191⟩,⟨(R u60 Z2949 60),Z6068,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3319,Z6382,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4280 u84 84),Z7261,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1637 88),(R Z5144 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2322 109),(R Z5616 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z314,Z3506,Z6612,Z314⟩,⟨(R u88 Z1134 88),(R Z4557 u103 103),(R Z7434 u80 80),(R u88 Z1134 88)⟩,⟨Z1859,(R Z5264 u120 120),Z1859,Z1859⟩,⟨(R u113 Z2507 113),Z5745,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z508,Z3696,Z6831,Z508⟩,⟨Z1347,(R (R Z4719 u120 120) u127 127),(R Z7540 u52 52),Z1347⟩,⟨(R Z2052 u8 8),(R Z5373 u84 84),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2746,(R Z5852 u127 127),Z2746,Z2746⟩⟩,⟨⟨Z601,Z4078,Z7082,Z601⟩,⟨(R u29 Z1470 29),(R Z5029 u103 103),Z7764,(R u29 Z1470 29)⟩,⟨Z2224,(R Z5517 u120 120),Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z6134,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z6432,(R u65 Z128 65)⟩,⟨Z936,Z4364,Z7309,Z936⟩,⟨Z1734,(R Z5174 u120 120),Z1734,Z1734⟩,⟨(R u45 Z2339 45),Z5657,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3566,(R Z6660 u52 52),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1175 88),Z4599,(R Z7459 u80 80),(R u88 Z1175 88)⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨(R u49 Z2528 49),(R (R Z5767 u103 103) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z539,Z3735,Z6875,Z539⟩,⟨Z1380,Z4932,(R Z7582 u52 52),Z1380⟩,⟨(R u109 Z2122 109),(R (R Z5392 u84 84) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z5966,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4123,(R Z7139 u52 52),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5053 u120 120) u127 127),(R Z7804 u52 52),(R u93 Z1492 93)⟩,⟨Z2244,(R Z5538 u120 120),Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),Z6200,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u60 Z3058 60) 64),Z6214,(R u1 Z8 1)⟩,⟨Z686,Z4146,(R Z7158 u52 52),Z686⟩,⟨(R u93 Z1497 93),Z5063,(R Z7818 u52 52),(R u93 Z1497 93)⟩,⟨Z2251,Z5546,Z2251,Z2251⟩⟩,⟨⟨Z155,Z3378,Z6444,Z155⟩,⟨Z954,(R Z4392 u103 103),(R Z7314 u52 52),Z954⟩,⟨Z1758,(R Z5182 u127 127),Z1758,Z1758⟩,⟨(R u109 Z2360 109),Z5666,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z392 72),Z3575,Z6674,(R u72 Z392 72)⟩,⟨(R u88 Z1181 88),Z4614,(R (R Z7468 u52 52) u80 80),(R u88 Z1181 88)⟩,⟨Z1937,(R Z5302 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2549 113),Z5774,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z545,Z3756,Z6896,Z545⟩,⟨Z1385,(R Z4940 u84 84),Z7593,Z1385⟩,⟨Z2145,(R Z5403 u84 84),Z2145,Z2145⟩,⟨Z2801,Z5980,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3202,Z6288,(R u65 Z31 65)⟩,⟨Z745,Z4183,(R Z7192 u80 80),Z745⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2277,Z5570,Z2277,Z2277⟩⟩,⟨⟨(R u1 Z206 1),Z3433,Z6534,(R u1 Z206 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4475,Z7373,(R (R Z1011 u24 24) u52 52)⟩,⟨(R Z1817 u103 103),Z5209,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2409 109),(R Z5697 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z466,Z3635,Z6744,Z466⟩,⟨(R u93 Z1292 93),(R (R Z4648 u103 103) u127 127),(R Z7495 u52 52),(R u93 Z1292 93)⟩,⟨Z1969,(R Z5335 u84 84),Z1969,Z1969⟩,⟨(R u49 Z2591 49),(R Z5801 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z566,Z3854,(R Z6953 u52 52),Z566⟩,⟨Z1412,(R Z4975 u120 120),Z7697,Z1412⟩,⟨Z2178,(R Z5450 u120 120),Z2178,Z2178⟩,⟨Z2893,Z6018,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3273 64),(R Z6336 u80 80),(R u65 Z64 65)⟩,⟨Z787,(R Z4238 u120 120),Z7225,Z787⟩,⟨(R u29 Z1569 29),Z5121,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2307 45),Z5601,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3471,Z6582,(R u72 Z276 72)⟩,⟨(R Z1119 u24 24),Z4531,(R (R Z7405 u52 52) u80 80),(R Z1119 u24 24)⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5721 u120 120),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z496,Z3674,(R Z6785 u80 80),Z496⟩,⟨Z1331,(R Z4695 u120 120),Z7527,Z1331⟩,⟨Z2002,(R (R Z5359 u84 84) u120 120),Z2002,Z2002⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z5830 u103 103),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z582,Z3883,Z7029,Z582⟩,⟨(R u60 Z1431 60),(R Z5013 u103 103),Z7738,(R u60 Z1431 60)⟩,⟨Z2209,Z5492,Z2209,Z2209⟩,⟨Z2978,Z6082,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,Z6406,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4331,(R Z7279 u52 52),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2328 109),Z5632,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3531,(R Z6630 u52 52),(R Z321 u8 8)⟩,⟨Z1146,Z4572,(R Z7440 u80 80),Z1146⟩,⟨Z1864,Z5275,Z1864,Z1864⟩,⟨(R u113 Z2512 113),(R Z5753 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z513,Z3713,(R Z6842 u52 52),Z513⟩,⟨Z1354,Z4904,(R Z7546 u52 52),Z1354⟩,⟨(R u72 Z2069 72),(R (R Z5378 u84 84) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2757,(R (R Z5859 u120 120) u127 127),Z2757,Z2757⟩⟩,⟨⟨(R Z612 u80 80),Z4095,Z7088,(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z5036,Z7780,(R u29 Z1477 29)⟩,⟨Z2232,(R Z5524 u103 103),Z2232,Z2232⟩,⟨(R u60 Z3006 60),(R Z6148 u52 52),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3065 60) 64),Z6224,(R u65 Z19 65)⟩,⟨Z695,Z4155,Z7163,Z695⟩,⟨(R u29 Z1502 29),(R Z5069 u120 120),Z7824,(R u29 Z1502 29)⟩,⟨(R u60 Z2256 60),(R Z5551 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z164 u8 8),Z3385,Z6504,(R Z164 u8 8)⟩,⟨Z962,(R Z4408 u120 120),Z7343,Z962⟩,⟨Z1762,(R Z5188 u120 120),Z1762,Z1762⟩,⟨(R u109 Z2364 109),Z5675,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z406,Z3589,Z6681,Z406⟩,⟨Z1200,(R Z4620 u127 127),(R (R Z7475 u52 52) u80 80),Z1200⟩,⟨Z1945,(R (R Z5309 u120 120) u127 127),Z1945,Z1945⟩,⟨(R u113 Z2553 113),(R Z5779 u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z550,Z3765,Z6918,Z550⟩,⟨Z1392,(R Z4946 u84 84),(R Z7618 u52 52),Z1392⟩,⟨Z2156,(R Z5410 u84 84),Z2156,Z2156⟩,⟨Z2810,Z5994,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3208 u128 128),(R Z6298 u80 80),(R u1 Z36 1)⟩,⟨Z767,Z4210,(R Z7198 u80 80),Z767⟩,⟨(R u93 Z1535 93),(R Z5101 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2286,(R Z5576 u127 127),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z232 65),Z3454,(R Z6546 u52 52),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),(R Z4498 u120 120),(R Z7383 u52 52),(R u29 Z1057 29)⟩,⟨Z1822,(R Z5218 u120 120),Z1822,Z1822⟩,⟨Z2444,(R Z5703 u120 120),Z2444,Z2444⟩⟩,⟨⟨Z475,Z3642,Z6757,Z475⟩,⟨Z1307,Z4666,Z7514,Z1307⟩,⟨Z1974,(R Z5341 u84 84),Z1974,Z1974⟩,⟨(R u113 Z2605 113),(R Z5806 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z570,Z3861,(R Z6965 u52 52),Z570⟩,⟨(R u60 Z1417 60),Z4981,Z7708,(R u60 Z1417 60)⟩,⟨Z2183,(R Z5456 u103 103),Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R Z6042 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3278 64),(R Z6344 u80 80),(R u65 Z68 65)⟩,⟨Z796,(R Z4250 u127 127),Z7243,Z796⟩,⟨(R u93 Z1590 93),(R Z5134 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z5607 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3493,Z6592,(R u72 Z286 72)⟩,⟨(R u88 Z1124 88),(R Z4540 u120 120),(R Z7412 u80 80),(R u88 Z1124 88)⟩,⟨Z1852,Z5256,Z1852,Z1852⟩,⟨(R u49 Z2492 49),(R (R Z5731 u103 103) u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z500,Z3682,(R Z6789 u80 80),Z500⟩,⟨Z1337,(R Z4706 u127 127),Z7532,Z1337⟩,⟨Z2033,(R (R Z5365 u84 84) u103 103),Z2033,Z2033⟩,⟨(R u113 Z2708 113),(R (R Z5837 u103 103) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z586,Z4050,Z7054,Z586⟩,⟨Z1442,(R Z5017 u120 120),(R Z7748 u52 52),Z1442⟩,⟨Z2214,(R Z5499 u120 120),Z2214,Z2214⟩,⟨Z2990,Z6092,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,Z6418,(R u65 Z115 65)⟩,⟨Z907,(R Z4338 u103 103),(R Z7296 u80 80),Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5157 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2332 45),(R Z5646 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3540,Z6644,(R u72 Z328 72)⟩,⟨Z1166,(R Z4588 u127 127),(R Z7451 u80 80),Z1166⟩,⟨Z1868,(R Z5281 u120 120),Z1868,Z1868⟩,⟨(R u113 Z2516 113),(R Z5757 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z525,Z3719,Z6859,Z525⟩,⟨Z1358,Z4916,(R Z7553 u52 52),Z1358⟩,⟨(R u45 Z2084 45),(R Z5383 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z5868 u127 127),Z2780,Z2780⟩⟩,⟨⟨(R Z617 u80 80),(R Z4106 u120 120),Z7093,(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z5042,Z7787,(R u93 Z1485 93)⟩,⟨Z2237,Z5530,Z2237,Z2237⟩,⟨Z3018,Z6170,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3115 29) 45),Z6250,(R u65 Z23 65)⟩,⟨(R Z719 u80 80),(R Z4160 u103 103),(R Z7173 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5078 u84 84),(R Z7835 u52 52),(R u29 Z1507 29)⟩,⟨(R u60 Z2261 60),Z5557,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u72 Z172 72),Z3408,(R Z6512 u52 52),(R u72 Z172 72)⟩,⟨(R Z985 u84 84),Z4431,Z7351,(R Z985 u84 84)⟩,⟨Z1787,(R Z5196 u84 84),Z1787,Z1787⟩,⟨(R u45 Z2385 45),(R Z5681 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z421 1),Z3595,Z6692,(R u1 Z421 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4633 u103 103) u120 120),(R Z7480 u80 80),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1950,(R Z5318 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2557 113),(R (R Z5785 u120 120) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z557,Z3816,(R Z6942 u80 80),Z557⟩,⟨Z1400,Z4961,Z7623,Z1400⟩,⟨Z2160,(R (R Z5417 u84 84) u127 127),Z2160,Z2160⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6002,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3265 60) 64),(R Z6310 u80 80),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4216,Z7206,(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5108,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2292 u124 124),(R Z5582 u120 120),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z256,Z3460,Z6554,Z256⟩,⟨(R u93 Z1082 93),(R Z4512 u127 127),Z7389,(R u93 Z1082 93)⟩,⟨Z1829,Z5225,Z1829,Z1829⟩,⟨(R u64 Z2454 64),Z5710,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z483,Z3649,Z6772,Z483⟩,⟨Z1318,Z4676,Z7518,Z1318⟩,⟨Z1984,(R Z5347 u84 84),Z1984,Z1984⟩,⟨(R u113 Z2615 113),(R Z5812 u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z574,Z3874,(R Z6986 u52 52),Z574⟩,⟨(R u60 Z1423 60),Z4996,(R Z7718 u52 52),(R u60 Z1423 60)⟩,⟨Z2187,Z5467,Z2187,Z2187⟩,⟨Z2942,Z6062,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u60 Z3283 60) 64),Z6372,Z87⟩,⟨(R Z803 u8 8),(R Z4269 u84 84),Z7253,(R Z803 u8 8)⟩,⟨Z1606,(R Z5140 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2319 109),Z5611,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3500,(R Z6606 u52 52),Z291⟩,⟨Z1131,(R Z4551 u127 127),(R (R Z7417 u52 52) u80 80),Z1131⟩,⟨Z1856,(R Z5260 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2498 49),(R Z5739 u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z504,Z3689,Z6810,Z504⟩,⟨Z1344,(R Z4715 u120 120),Z7536,Z1344⟩,⟨Z2042,(R (R Z5369 u84 84) u120 120),Z2042,Z2042⟩,⟨(R u113 Z2720 113),(R Z5846 u127 127),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z595,Z4055,(R (R Z7076 u52 52) u80 80),Z595⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5025 u120 120),(R Z7757 u52 52),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2220,(R (R Z5505 u120 120) u127 127),Z2220,Z2220⟩,⟨(R Z2994 u124 124),(R Z6112 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R Z6426 u52 52),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R Z4354 u120 120),(R Z7303 u80 80),(R Z932 u84 84)⟩,⟨Z1727,(R Z5167 u103 103),Z1727,Z1727⟩,⟨(R u45 Z2336 45),Z5653,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z334 72),Z3561,(R Z6656 u52 52),(R u72 Z334 72)⟩,⟨(R Z1171 u24 24),(R Z4592 u103 103),(R Z7456 u80 80),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5287 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2521 113),(R Z5763 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z534,Z3725,(R Z6870 u52 52),Z534⟩,⟨Z1365,Z4928,Z7559,Z1365⟩,⟨(R u109 Z2115 109),(R Z5388 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2784 u120 120),Z5958,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4115,Z7124,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),Z5049,(R Z7797 u52 52),(R u93 Z1489 93)⟩,⟨Z2241,(R Z5534 u103 103),Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),Z6194,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3151 93) 109),(R Z6270 u52 52),(R u65 Z27 65)⟩,⟨Z724,Z4170,Z7185,Z724⟩,⟨(R u93 Z1527 93),(R Z5083 u84 84),Z7844,(R u93 Z1527 93)⟩,⟨Z2270,(R (R Z5562 u103 103) u120 120),Z2270,Z2270⟩⟩,⟨⟨(R u72 Z185 72),Z3417,Z6518,(R u72 Z185 72)⟩,⟨Z992,(R Z4455 u120 120),(R Z7364 u52 52),Z992⟩,⟨(R Z1812 u103 103),(R (R Z5200 u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2395 45),(R Z5689 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3615,Z6704,(R u65 Z446 65)⟩,⟨Z1278,(R Z4643 u103 103),Z7491,Z1278⟩,⟨Z1957,(R Z5329 u84 84),Z1957,Z1957⟩,⟨(R u49 Z2587 49),(R (R Z5795 u103 103) u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z562,Z3826,Z6949,Z562⟩,⟨Z1408,Z4969,Z7689,Z1408⟩,⟨Z2174,Z5429,Z2174,Z2174⟩,⟨Z2843,Z6010,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u60 Z3269 60) 64),(R (R Z6326 u52 52) u80 80),(R u1 Z44 1)⟩,⟨Z780,Z4227,Z7211,Z780⟩,⟨(R u29 Z1565 29),(R Z5114 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2298 45),(R Z5594 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3465,Z6572,(R Z269 u8 8)⟩,⟨Z1101,Z4520,(R Z7401 u80 80),Z1101⟩,⟨(R Z1839 u52 52),(R Z5239 u103 103),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2472,(R Z5716 u127 127),Z2472,Z2472⟩⟩,⟨⟨Z489,Z3654,(R Z6780 u80 80),Z489⟩,⟨Z1327,(R Z4690 u127 127),Z7523,Z1327⟩,⟨Z1996,(R Z5353 u84 84),Z1996,Z1996⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z5822 u103 103) u127 127),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z578,Z3878,(R Z7003 u52 52),Z578⟩,⟨Z1427,(R Z5004 u103 103),Z7725,Z1427⟩,⟨Z2197,(R Z5477 u120 120),Z2197,Z2197⟩,⟨(R u60 Z2958 60),Z6070,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z6385,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4296 u84 84),(R Z7266 u52 52),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1643 88),Z5146,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2323 109),Z5620,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z315,Z3512,Z6613,Z315⟩,⟨(R u88 Z1135 88),(R Z4558 u103 103),(R Z7435 u80 80),(R u88 Z1135 88)⟩,⟨Z1860,(R Z5267 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2508 113),(R Z5746 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z509,Z3707,Z6832,Z509⟩,⟨Z1348,(R (R Z4720 u120 120) u127 127),Z7541,Z1348⟩,⟨(R Z2053 u8 8),(R (R Z5374 u84 84) u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2748,(R Z5853 u120 120),Z2748,Z2748⟩⟩,⟨⟨Z605,Z4079,Z7084,Z605⟩,⟨(R u29 Z1472 29),(R Z5030 u103 103),(R Z7770 u52 52),(R u29 Z1472 29)⟩,⟨Z2225,(R Z5520 u127 127),Z2225,Z2225⟩,⟨Z2999,Z6136,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,Z6434,(R u65 Z129 65)⟩,⟨Z941,(R Z4367 u127 127),Z7310,Z941⟩,⟨Z1735,Z5176,Z1735,Z1735⟩,⟨(R u109 Z2356 109),(R Z5659 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3568,(R Z6662 u52 52),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1177 88),Z4604,(R Z7461 u80 80),(R u88 Z1177 88)⟩,⟨Z1925,(R Z5294 u120 120),Z1925,Z1925⟩,⟨(R u49 Z2529 49),Z5769,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z541,Z3737,Z6876,Z541⟩,⟨Z1381,(R Z4933 u120 120),Z7584,Z1381⟩,⟨Z2133,(R (R (R Z5393 u84 84) u103 103) u120 120),Z2133,Z2133⟩,⟨Z2790,Z5968,Z2790,Z2790⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4124,Z7141,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5056 u127 127),(R Z7806 u52 52),(R u93 Z1493 93)⟩,⟨(R u60 Z2245 60),(R Z5541 u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),Z6202,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36672 ok36672)
