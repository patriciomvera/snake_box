import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s41064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13503584176538450182190) (lf 8707529810309797806088) (lf 57349)) (node (lf 7896026202252887867526) (lf 3375485) (lf 127556637229126) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 116557896908816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513262256791060552) (lf 747682759824424974) (lf 1513262256791060552) (lf 1513262256791060552))) (node (node (lf 13356032135) (lf 2056435) (lf 96766418878476) (lf 13356032135)) (node (lf 319523) (lf 878301993364799516) (lf 8707691961886615994416) (lf 319523)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 999917328870719638) (lf 1130517865746268182) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 112711552835717) (lf 3178789) (lf 8707908115977032499214) (lf 112711552835717)) (node (lf 11745468587) (lf 11678277678) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 7896125293534955274286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523604055) (lf 137999850078246) (lf 8523604055) (lf 8523604055))) (node (node (lf 936845489248256136) (lf 3391821) (lf 7674638250666331865110) (lf 936845489248256136)) (node (lf 35737416605713) (lf 1144030864524427348) (lf 35737416605713) (lf 35737416605713)) (node (lf 1044949476249747592) (lf 698136016694919176) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547845) (lf 108862053744710) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1204363) (lf 16443662515) (lf 9127526408) (lf 1204363)) (node (lf 10330573028832560988180) (lf 774708755769425936) (lf 135255768875116) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 95667712540696) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704933395) (lf 1130533258372415502) (lf 5704933395) (lf 5704933395))) (node (node (lf 10268778631) (lf 794689) (lf 8707601870102859120652) (lf 10268778631)) (node (lf 15369281669) (lf 783715955963707422) (lf 936845485422542896) (lf 15369281669)) (node (lf 864795044384964764) (lf 7896125284738862252062) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12691760790363645214744) (lf 16845766704) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9961376916589078724614) (lf 3522861) (lf 135249863294996) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 1144013269854871604) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687899719) (lf 7822338320538517733428) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 936845489918836784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3424599) (lf 108862657576996) (lf 46732801155093)) (node (lf 3691421747) (lf 5829855753602429288464) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1071971070926241872) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 9002803816279254106120) (lf 4630814725)) (node (lf 1286299) (lf 9664225296) (lf 828752497295687716) (lf 1286299)) (node (lf 12953526453) (lf 86871887822876) (lf 12953526453) (lf 12953526453)) (node (lf 102762089264516544363790356) (lf 828747553519894548) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 11476770955) (lf 3260681) (lf 6051207674188580175886) (lf 11476770955)) (node (lf 15503515783) (lf 1008893184392585246) (lf 1062950674377670712) (lf 15503515783)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 15973179502) (lf 1810587) (lf 1810587))) (node (node (lf 10671480967) (lf 3473719) (lf 8560172037099036901396) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 918839882200670272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 116560447045686) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1130512370469748792) (lf 1925349) (lf 1925349))) (node (node (lf 117110136348821) (lf 3514795) (lf 130853024677926) (lf 117110136348821)) (node (lf 31339638464533) (lf 7822122127965194256400) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 1130484879725854732) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 1099005862830047336) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 4764803079) (lf 140204310421719) (lf 9003074032256896827400) (lf 4764803079)) (node (lf 8117414155484147122316) (lf 954852741401444376) (lf 6789194543922755797030) (lf 8117414155484147122316)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 1761367) (lf 10403102742) (lf 1761367) (lf 1761367))) (node (node (lf 81000833945388945089052676) (lf 3277079) (lf 6789140487533087719438) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 954857689941966892) (lf 8707908152260916215888) (lf 12416491657)) (node (lf 106115490054320) (lf 116559775957036) (lf 106115490054320) (lf 106115490054320)) (node (lf 6241820749) (lf 1130531060825522212) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389073414974177288) (lf 3506497) (lf 134150485868566) (lf 10035389073414974177288)) (node (lf 91277957943850287122137102) (lf 13422362691) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135164195684672269221896) (lf 117661166649416) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349))) (node (node (lf 87421443301523) (lf 3162479) (lf 12348751928) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7895990169053459496976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13624729743) (lf 1044920335097200652) (lf 13624729743) (lf 13624729743)) (node (lf 7315693645) (lf 6493884492663606050824) (lf 7315693645) (lf 7315693645))))) (node (node (node (node (lf 286727) (lf 140203773485231) (lf 6789077433839769534472) (lf 286727)) (node (lf 13745439023113) (lf 3473789) (lf 135253218738246) (lf 13745439023113)) (node (lf 101717107859607) (lf 6346382606463792283672) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206733) (lf 1130504671069667342) (lf 15101206733) (lf 15101206733))) (node (node (lf 40133315338247) (lf 2089087) (lf 114358605185036) (lf 40133315338247)) (node (lf 1466531) (lf 918823944650850332) (lf 7674728336952530599984) (lf 1466531)) (node (lf 4094074925) (lf 94568603549726) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7527046280383705464964) (lf 3309861) (lf 675621313871790100) (lf 7527046280383705464964)) (node (lf 15772016811) (lf 864790095440904244) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 8265105211006091182126) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 1130533259983028262) (lf 1843423) (lf 1843423))) (node (node (lf 82814444134824463330082835) (lf 3539277) (lf 828744800714293270) (lf 82814444134824463330082835)) (node (lf 11879702701) (lf 14362001475) (lf 11879702701) (lf 11879702701)) (node (lf 15772262603) (lf 10402988040) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1062958374113345606) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1597587) (lf 2007157) (lf 135249057988616) (lf 1597587)) (node (lf 101715094462613) (lf 878297594512916496) (lf 7231871364596804927524) (lf 101715094462613)) (node (lf 1405158271937331224) (lf 105563317338136) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16309215443) (lf 1130537656418992142) (lf 16309215443) (lf 16309215443))) (node (node (lf 9731907717) (lf 3219847) (lf 6789194529629104635916) (lf 9731907717)) (node (lf 1368103) (lf 819741998096760862) (lf 1062946276331159600) (lf 1368103)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 13154607172) (lf 761939) (lf 761939))) (node (node (lf 96216999387275) (lf 3506479) (lf 738671708655091732) (lf 96216999387275)) (node (lf 90673421238059478307651596) (lf 954863187500105782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095056) (lf 1044931880975925296) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 99516071190675) (lf 3277145) (lf 129753378816036) (lf 99516071190675)) (node (lf 12148170899) (lf 6715299469142098378768) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 137997836812296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 127553751547992) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 13221568645) (lf 13798732086116386390102) (lf 882780299661443080) (lf 13221568645)) (node (lf 1286173) (lf 734172511369134104) (lf 7305793448880598712356) (lf 1286173)) (node (lf 1515701) (lf 7084324429206577840156) (lf 1515701) (lf 1515701)) (node (lf 117112149942421) (lf 1130512368053829652) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 96766553096206) (lf 7453250302387237781643)) (node (lf 12416508069) (lf 1144003926154002462) (lf 8707800059272789360708) (lf 12416508069)) (node (lf 17114325167) (lf 100067101294636) (lf 17114325167) (lf 17114325167)) (node (lf 1826971) (lf 16509747227) (lf 1826971) (lf 1826971))) (node (node (lf 1187857) (lf 3277113) (lf 1062930883168370708) (lf 1187857)) (node (lf 26941189349415) (lf 1008911876090257472) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166964745) (lf 139650191573046) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 138001058037816) (lf 1925351) (lf 1925351))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 107763951239216) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 7084261372214724771856) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 738675560435449868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908937) (lf 1071986464089030764) (lf 1908937) (lf 1908937)))) (node (node (node (lf 2617434119) (lf 9372058511608756486326) (lf 5534689831825006821388) (lf 2617434119)) (node (lf 10551960982613777399822) (lf 13087473688) (lf 9076590809066900946982) (lf 10551960982613777399822)) (node (lf 1564851) (lf 105563585773596) (lf 1564851) (lf 1564851)) (node (lf 65426915254295) (lf 747682760361295894) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 112709673787531) (lf 3375389) (lf 8560027918612425900046) (lf 112709673787531)) (node (lf 15637881009) (lf 13087637548) (lf 8781713156148537688168) (lf 15637881009)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 6241755165) (lf 1107975678689460260) (lf 6241755165) (lf 6241755165))) (node (node (lf 79724190736521) (lf 3227973) (lf 6789140491931134230550) (lf 79724190736521)) (node (lf 131403519221903) (lf 1144024269602144328) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514274869385) (lf 9371900864724097204300) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1044942876092203076) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985504407) (lf 3342703) (lf 134152767569976) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7822230214356251344912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040648847) (lf 1130534357749841932) (lf 16040648847) (lf 16040648847)) (node (lf 13429720636300764741676) (lf 7674476113383164837896) (lf 13429720636300764741676) (lf 13429720636300764741676))))) (node (node (node (node (lf 1138821) (lf 16040911023) (lf 8707538817509052563464) (lf 1138821)) (node (lf 48929945346057) (lf 3473791) (lf 135253889826896) (lf 48929945346057)) (node (lf 135801968320663) (lf 8264852997332330070040) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206673) (lf 1130512367651176462) (lf 15101206673) (lf 15101206673))) (node (node (lf 79791760533807327459983364) (lf 140204310388927) (lf 134149814779916) (lf 79791760533807327459983364)) (node (lf 10773348927599370608674) (lf 954848888547205148) (lf 8781532981377116962864) (lf 10773348927599370608674)) (node (lf 499757) (lf 95668115193886) (lf 499757) (lf 499757)) (node (lf 53332287348809) (lf 1130537656955863062) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1171471) (lf 3227943) (lf 101165002326036) (lf 1171471)) (node (lf 26941055131685) (lf 918833290969448500) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840311429) (lf 100067638165556) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351))) (node (node (lf 12013723795) (lf 3375445) (lf 891795195497594902) (lf 12013723795)) (node (lf 11879702673) (lf 15033172035) (lf 11879702673) (lf 11879702673)) (node (lf 15772246155) (lf 1130494775062216712) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 1098987171132375110) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1409359877) (lf 13724904574675183108148) (lf 8560036922513145774088) (lf 1409359877)) (node (lf 101165338640532) (lf 900809545336029200) (lf 7231916400593078714404) (lf 101165338640532)) (node (lf 101717107974297) (lf 116558433779736) (lf 101717107974297) (lf 101717107974297)) (node (lf 1744981) (lf 1130485979774369812) (lf 1744981) (lf 1744981))) (node (node (lf 10268844169) (lf 3350935) (lf 7674674273965792755724) (lf 10268844169)) (node (lf 10847144912193109418018) (lf 900806791725080606) (lf 8707908134668730171440) (lf 10847144912193109418018)) (node (lf 8523341879) (lf 139648580960286) (lf 8523341879) (lf 8523341879)) (node (lf 778315) (lf 13959913552) (lf 778315) (lf 778315))) (node (node (lf 9731956871) (lf 3309873) (lf 6789194534027151147028) (lf 9731956871)) (node (lf 97318390243469) (lf 963877534855512118) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 876645) (lf 1071953478740197424) (lf 876645) (lf 876645))) (node (node (lf 86321931657349) (lf 3440987) (lf 96768163708966) (lf 86321931657349)) (node (lf 16308920467) (lf 7895891089861657165840) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 1130533257969762312) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 138004682096728) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11074183301) (lf 16577880279) (lf 891787498916200456) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 810737553325326360) (lf 8560181053094384680996) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 94568469331996) (lf 12953526425) (lf 12953526425)) (node (lf 134705007206549) (lf 137998642118676) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 24740152582149) (lf 3375377) (lf 114358739402766) (lf 24740152582149)) (node (lf 11879637129) (lf 810742501865848876) (lf 1062957271447437380) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 105564659515436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056395) (lf 792723704772952100) (lf 2056395) (lf 2056395))) (node (node (lf 26939175854089) (lf 3440955) (lf 96767089967126) (lf 26939175854089)) (node (lf 61026184060943) (lf 1144019869408149568) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 112163071557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891))) (node (node (lf 30238650343447) (lf 3260777) (lf 127555160834096) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 6420241635954756255760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730827) (lf 828747552983023628) (lf 16040730827) (lf 16040730827)) (node (lf 16040960235) (lf 1099009161364930670) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10134560903) (lf 16443580601) (lf 8707529812508821061644) (lf 10134560903)) (node (lf 122606218043535) (lf 711654507528044572) (lf 1062940778773020710) (lf 122606218043535)) (node (lf 1466539) (lf 7896125283639350624284) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215151126) (lf 828744798566572054) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 86321394720901) (lf 3490077) (lf 7674638246268285353998) (lf 86321394720901)) (node (lf 1044936280432230564) (lf 900815593925050414) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 1130504672680280102) (lf 15101304989) (lf 15101304989))) (node (node (lf 114908697059465) (lf 3211591) (lf 8560027923010472411158) (lf 114908697059465)) (node (lf 8781505959783715651750) (lf 13691543628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 117661971955796) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782161559) (lf 3277173) (lf 13154058308) (lf 118209782161559)) (node (lf 34638441930791) (lf 100065222246416) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071978771065159822) (lf 1130538755796418572) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130307833233580) (lf 9076428662987640897544) (lf 130307833233580) (lf 130307833233580))))) (node (node (node (node (lf 1138823) (lf 7986913395) (lf 101164197019656) (lf 1138823)) (node (lf 48932092846101) (lf 734170311808974864) (lf 16375513176) (lf 48932092846101)) (node (lf 9076626847213796245654) (lf 7527046284777389129752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229187940496) (lf 137998239465486) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 9740205143287027277828) (lf 1148555359906676926) (lf 7231862344203410636812) (lf 9740205143287027277828)) (node (lf 11611185285) (lf 1144003926019784732) (lf 891809489148756016) (lf 11611185285)) (node (lf 12953559197) (lf 7527091324072197799966) (lf 12953559197) (lf 12953559197)) (node (lf 53332287332377) (lf 11141341222) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 25840603766799) (lf 3375405) (lf 127553281785876) (lf 25840603766799)) (node (lf 26941055082509) (lf 12080930868) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 882802294390292528) (lf 17114587295) (lf 17114587295))) (node (node (lf 15944596496403) (lf 3490133) (lf 91270471270436) (lf 15944596496403)) (node (lf 106114751766673) (lf 17046986878) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551710733) (lf 1130504670667014152) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798663) (lf 138002668650576) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 2483134469) (lf 16443547829) (lf 7674638242969750470664) (lf 2483134469)) (node (lf 1269787) (lf 954842291477438480) (lf 9002803831672416895012) (lf 1269787)) (node (lf 12953526455) (lf 139648178307096) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610133) (lf 747682760227078164) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 936825694213242892) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 954849988058832926) (lf 882806687940509752) (lf 12282355879)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 15570526312) (lf 1827037) (lf 1827037))) (node (node (lf 96217938911371) (lf 3522869) (lf 792714904183635988) (lf 96217938911371)) (node (lf 130303739076749) (lf 1144014369366499382) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 843843) (lf 1130538758212337712) (lf 843843) (lf 843843))) (node (node (lf 117108257235077) (lf 3375457) (lf 114360350015526) (lf 117108257235077)) (node (lf 31339638579221) (lf 6420169578360718196752) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960662733) (lf 1107970729612066824) (lf 130306960662733) (lf 130306960662733)) (node (lf 1621353597059760200) (lf 1062977065811017832) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1105927) (lf 17114783927) (lf 8707800026287440527368) (lf 1105927)) (node (lf 846763051944411276) (lf 864780748853870616) (lf 1107975676206186532) (lf 846763051944411276)) (node (lf 516147) (lf 7379508363183486566428) (lf 516147) (lf 516147)) (node (lf 1098999269653364884) (lf 1071941933398343700) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 42333143932933) (lf 3522833) (lf 130851414065166) (lf 42333143932933)) (node (lf 15637733513) (lf 900814494413422636) (lf 8560226107782356140102) (lf 15637733513)) (node (lf 869299194305118384) (lf 9371846803936382615596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361882121) (lf 3350935) (lf 114359276273686) (lf 44531361882121)) (node (lf 61026049777679) (lf 918844288233209928) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 123158187999296) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 1107986673805738040) (lf 1990819) (lf 1990819))) (node (node (lf 47830836371475) (lf 3178861) (lf 135251742343216) (lf 47830836371475)) (node (lf 134702591025301) (lf 94567664025616) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027382927) (lf 1130512367516958732) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023324234301610) (lf 5239505895649074839560) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 11208351879) (lf 135256306679992) (lf 675616915825278988) (lf 11208351879)) (node (lf 999903581552459918) (lf 878297595318222876) (lf 7305739412282139934768) (lf 999903581552459918)) (node (lf 2056363) (lf 117658213859356) (lf 2056363) (lf 2056363)) (node (lf 118211661586583) (lf 1130511268676403222) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479126669) (lf 3440927) (lf 882783598196326414) (lf 112710479126669)) (node (lf 1044936280432214152) (lf 954858789453594670) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115943860034904130) (lf 105564793733166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1008927826794610844) (lf 1130512369261789222) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 792713258540826760) (lf 3342663) (lf 7305658333195195957270) (lf 792713258540826760)) (node (lf 1450033) (lf 1144026463994478659) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747652) (lf 139652339056726) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241445) (lf 1107993270875504708) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782210711) (lf 3277175) (lf 134153572876356) (lf 118209782210711)) (node (lf 30239992635415) (lf 7896107262643771342864) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395977) (lf 1130485979371716622) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307430383788) (lf 5534689829625983565832) (lf 130307430383788) (lf 130307430383788)))))) (node (node (node (node (node (lf 90117) (lf 1648378493627318318) (lf 82472499068936) (lf 90117)) (node (lf 7896026205551489900678) (lf 3391869) (lf 129755660517446) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 117657408552976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1513254010118275088) (lf 1130494775464869902) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 7305658333200028598407) (lf 2056427) (lf 101164465455116) (lf 7305658333200028598407)) (node (lf 1351843) (lf 864780749122306076) (lf 9002839867066505691184) (lf 1351843)) (node (lf 4362575917) (lf 7379472335485979164702) (lf 4362575917) (lf 4362575917)) (node (lf 1108007568553951382) (lf 85222218203158) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 112711552966797) (lf 3195173) (lf 82473304375316) (lf 112711552966797)) (node (lf 11611234443) (lf 13087653934) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 112161863598126) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1044926383417786406) (lf 6376054815) (lf 6376054815))) (node (node (lf 936845489248239752) (lf 3440973) (lf 792716003695263766) (lf 936845489248239752)) (node (lf 1369121227842879504) (lf 1144030862041055299) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1044949476249731208) (lf 1130481580922486792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443547813) (lf 138001997561926) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1335435) (lf 16577880275) (lf 127552476479496) (lf 1335435)) (node (lf 10330573028832560988168) (lf 774698305241579536) (lf 135255903092846) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 7379508360984463310872) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867))) (node (node (lf 110511187370119) (lf 3162371) (lf 8781388846397831544844) (lf 110511187370119)) (node (lf 99517413499013) (lf 810737553727979550) (lf 8560226095687728234544) (lf 99517413499013)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438467608) (lf 12348489755) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9961448974183116652550) (lf 3359023) (lf 6125057704176870785044) (lf 9961448974183116652550)) (node (lf 90671650296583557193433100) (lf 864791188510081078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504451858498) (lf 7896125296833490157620) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123709958095056) (lf 1130517867491098672) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46732801187861) (lf 3490135) (lf 114360215797796) (lf 46732801187861)) (node (lf 7717953587) (lf 6346364587667236257808) (lf 7717953587) (lf 7717953587)) (node (lf 100344237589254090412032012) (lf 936833943771676680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1130534362313244752) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 9463472261) (lf 69826975260759) (lf 9076590792574226530312) (lf 9463472261)) (node (lf 1302683) (lf 13087408144) (lf 8560118002699601379364) (lf 1302683)) (node (lf 106115288703129) (lf 6420241642551826022428) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726248130400632852) (lf 1130504671472320532) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 13624254603) (lf 3293449) (lf 675618015336906766) (lf 13624254603)) (node (lf 127005875364007) (lf 10940039198) (lf 1071957873766629432) (lf 127005875364007)) (node (lf 12819292319) (lf 98967589650476) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 16846274670) (lf 1827027) (lf 1827027))) (node (node (lf 11745222791) (lf 3506487) (lf 891794095985967124) (lf 11745222791)) (node (lf 8707709974640019669132) (lf 954868685058244672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 936849887965347896) (lf 1990885) (lf 1990885))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 134151559610406) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 85771570872336) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 698140415009931276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908967) (lf 1130537662458789992) (lf 1908967) (lf 1908967)))) (node (node (node (lf 1543626759) (lf 140204310421687) (lf 78074720927756) (lf 1543626759)) (node (lf 1302559) (lf 963859940656201752) (lf 7231916401692590342182) (lf 1302559)) (node (lf 1548459) (lf 9371765730346996776988) (lf 1548459) (lf 1548459)) (node (lf 48934106587207) (lf 16845553686) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 81000834017446539126980612) (lf 3408153) (lf 7231862345302922264590) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 1008900880973979692) (lf 1062977062656868440) (lf 15637880997)) (node (lf 565315) (lf 117659287601196) (lf 565315) (lf 565315)) (node (lf 761941) (lf 1062939682415673380) (lf 761941) (lf 761941))) (node (node (lf 10035389090457605750796) (lf 3547567) (lf 135249997512726) (lf 10035389090457605750796)) (node (lf 131403519221931) (lf 13423370312) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754491495030974873608) (lf 123158724870216) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047258181) (lf 1130517868833275972) (lf 7047258181) (lf 7047258181))) (node (node (lf 100615582834835) (lf 3244399) (lf 127555697705016) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 95667175669776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040681615) (lf 1130531059214909452) (lf 16040681615) (lf 16040681615)) (node (lf 7315693613) (lf 6789032397843495747592) (lf 7315693613) (lf 7315693613))))) (node (node (node (node (lf 548871) (lf 16040943791) (lf 7305586267904576503816) (lf 548871)) (node (lf 31337759301653) (lf 3539325) (lf 13959364688) (lf 31337759301653)) (node (lf 135802102669479) (lf 7379400274593406222360) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 882790748645785614) (lf 14027432081) (lf 14027432081))) (node (node (lf 40133852209159) (lf 8523800687) (lf 9395961868) (lf 40133852209159)) (node (lf 1351717) (lf 918820090991370268) (lf 882802289893998640) (lf 1351717)) (node (lf 4094074909) (lf 7084333437505344225310) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 1130533258909286422) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7527046286980976582794) (lf 3326245) (lf 90169885884436) (lf 7527046286980976582794)) (node (lf 15771984011) (lf 864790088998453300) (lf 15771984011) (lf 15771984011)) (node (lf 125907571875973) (lf 117659421818926) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114603743) (lf 1071947981182058534) (lf 17114603743) (lf 17114603743))) (node (node (lf 10134659219) (lf 3178833) (lf 8707691947592964833302) (lf 10134659219)) (node (lf 106114751783085) (lf 1144031961552699459) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 16845438984) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1130533262130511942) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 7158066364012550996100) (lf 7852679253) (lf 8707601867903835865096) (lf 7158066364012550996100)) (node (lf 101715094462601) (lf 819744752043212816) (lf 7305658340891777351716) (lf 101715094462601)) (node (lf 1405158271937314840) (lf 7822320290746845429784) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14430134419) (lf 1107970730014720014) (lf 14430134419) (lf 14430134419))) (node (node (lf 10268778629) (lf 3260675) (lf 7674638245168773726220) (lf 10268778629)) (node (lf 30239724199943) (lf 864780749256523806) (lf 1071953475720118320) (lf 30239724199943)) (node (lf 8523358271) (lf 9371909846634584522782) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 16845930564) (lf 761931) (lf 761931))) (node (node (lf 9731956875) (lf 3178801) (lf 8560027921910960783380) (lf 9731956875)) (node (lf 90673421238059478307602444) (lf 954863182198366262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430052551) (lf 123157382692916) (lf 14430052551) (lf 14430052551)) (node (lf 15101313232) (lf 1130531061630828592) (lf 15101313232) (lf 15101313232))) (node (node (lf 117108257235091) (lf 3293529) (lf 130852890460196) (lf 117108257235091)) (node (lf 16308936883) (lf 7379382255796850196496) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 138004279394392) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 10000375941) (lf 13798732086116386390070) (lf 8560172030501967134728) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 702645109250031640) (lf 882795692824231972) (lf 10478020865789331144716)) (node (lf 12416622745) (lf 7379472334386467536924) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319253) (lf 936833944576983060) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 1155085) (lf 3293453) (lf 101164599672846) (lf 1155085)) (node (lf 11208532105) (lf 1144001175226966046) (lf 8781587035567761784900) (lf 11208532105)) (node (lf 17114325151) (lf 7379562415175108132908) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 16510050422) (lf 1728715) (lf 1728715))) (node (node (lf 9346855575561) (lf 3309881) (lf 8707908119275567382548) (lf 9346855575561)) (node (lf 26941189349391) (lf 12886237248) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1044936279022436408) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957683957892) (lf 3178857) (lf 108863462883376) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 7379409277394614468624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 747682759690207244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1130534364192292972) (lf 1925227) (lf 1925227)))) (node (node (node (lf 4764917767) (lf 16577896681) (lf 81373255860236) (lf 4764917767)) (node (lf 10551960982613777367054) (lf 1144003925751349272) (lf 828753596807315494) (lf 10551960982613777367054)) (node (lf 1564843) (lf 7527172387765978988572) (lf 1564843) (lf 1564843)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 95118293049483) (lf 3391773) (lf 9002749776382260445198) (lf 95118293049483)) (node (lf 15637815433) (lf 810743601377476654) (lf 9003074085033454960744) (lf 15637815433)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 761885) (lf 792724804284579878) (lf 761885) (lf 761885))) (node (node (lf 97316511015053) (lf 3293509) (lf 7231862349700968775702) (lf 97316511015053)) (node (lf 131403384971407) (lf 954875282128011340) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 117661435084876) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1130531062973005892) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171548823) (lf 3482023) (lf 135252279214136) (lf 118208171548823)) (node (lf 1499191) (lf 98965710602256) (lf 1499191) (lf 1499191)) (node (lf 1071978771065159878) (lf 1098963530625744908) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130307900154029) (lf 630578720528236552) (lf 130307900154029) (lf 130307900154029))))) (node (node (node (node (lf 1204357) (lf 17114718383) (lf 90169080578056) (lf 1204357)) (node (lf 48932092846103) (lf 3506559) (lf 15570108504) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 86871619387416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 936833944174329870) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 9740205138888510980100) (lf 1148555360443678942) (lf 135249326424076) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 1008892084880957468) (lf 9002893910262034235440) (lf 10773348923200854310916)) (node (lf 499741) (lf 7896017198347805163550) (lf 499741) (lf 499741)) (node (lf 53332287348761) (lf 1130538756467507222) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 17043571204107) (lf 3260711) (lf 107762072190996) (lf 17043571204107)) (node (lf 26941055131661) (lf 954862087988478004) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377182341) (lf 9371765743541136310324) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111))) (node (node (lf 14161207443) (lf 3391829) (lf 936831191771381782) (lf 14161207443)) (node (lf 106114751783057) (lf 15033983072) (lf 106114751783057) (lf 106114751783057)) (node (lf 1679437) (lf 792718755695558664) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 2483101701) (lf 16443662549) (lf 6789194527430081380360) (lf 2483101701)) (node (lf 828746454143238280) (lf 900827137522073616) (lf 7305703376888051138596) (lf 828746454143238280)) (node (lf 12416639157) (lf 8265105198911463276568) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 10403086356) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 110511187435657) (lf 3449251) (lf 8707691942095406694412) (lf 110511187435657)) (node (lf 10847144907794593103878) (lf 918823944785068062) (lf 8781695110963702595632) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 6641611587432091074604) (lf 4228243487) (lf 4228243487)) (node (lf 680011) (lf 720923) (lf 680011) (lf 680011))) (node (node (lf 96217938927759) (lf 3375413) (lf 7231916391796985692180) (lf 96217938927759)) (node (lf 130304007577765) (lf 1008906378532118582) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 7822284278442500816950) (lf 14430036103) (lf 14430036103)) (node (lf 942181) (lf 1098975076504469552) (lf 942181) (lf 942181))) (node (node (lf 99516339658901) (lf 3473755) (lf 101166210285606) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 83572547584016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 1071941932593037320) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 134150821412952) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 13221666949) (lf 16577880247) (lf 8560181037701221892104) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 810731500307120152) (lf 1044925280483475492) (lf 85837127663780156267462668)) (node (lf 1515673) (lf 7527055294175667142684) (lf 1515673) (lf 1515673)) (node (lf 134704470204565) (lf 1044920335634071572) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 24740957921293) (lf 3408145) (lf 9530179598) (lf 24740957921293)) (node (lf 15637815463) (lf 810742495423397932) (lf 1071964470836396100) (lf 15637815463)) (node (lf 106115691389105) (lf 7527172396562072010796) (lf 106115691389105) (lf 106115691389105)) (node (lf 1663131) (lf 828752501791981604) (lf 1663131) (lf 1663131))) (node (node (lf 44531361898505) (lf 3473723) (lf 101165136543766) (lf 44531361898505)) (node (lf 25841409253391) (lf 1144019866924638272) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315))) (node (node (lf 47830836387863) (lf 3309929) (lf 129754184122416) (lf 47830836387863)) (node (lf 134702322573461) (lf 6641602564839673528336) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027415695) (lf 1130504670935449612) (lf 14027415695) (lf 14027415695)) (node (lf 15906726091) (lf 1130537662861443182) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11208302727) (lf 16510779624) (lf 82472767504396) (lf 11208302727)) (node (lf 855771350710796430) (lf 774708756574732316) (lf 1071947978161979430) (lf 855771350710796430)) (node (lf 1466523) (lf 112160655638556) (lf 1466523) (lf 1466523)) (node (lf 103367511432038939215052822) (lf 828747553654112278) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 95117487743109) (lf 3522845) (lf 792711605648752654) (lf 95117487743109)) (node (lf 1044931881714614408) (lf 900827139535339566) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 882796796832153638) (lf 14832804045) (lf 14832804045))) (node (node (lf 114908697043081) (lf 3227975) (lf 8781388851895389683734) (lf 114908697043081)) (node (lf 8781442908838841073806) (lf 13690830915) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532435) (lf 3211639) (lf 127556503011396) (lf 118208171532435)) (node (lf 31339772698647) (lf 7379562399781945344016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065127054) (lf 698139315632504846) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1067481769849749676) (lf 78074452492296) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1204359) (lf 13651122103080490516530) (lf 107761266884616) (lf 1204359)) (node (lf 48932092846089) (lf 684626312694005776) (lf 16509747288) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 94568200896536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 1044920335231418382) (lf 1728595) (lf 1728595))) (node (node (lf 84122371432583) (lf 9408965512754617893054) (lf 7305649320498383061004) (lf 84122371432583)) (node (lf 15369347237) (lf 1144000075715338268) (lf 8560181059691454447664) (lf 15369347237)) (node (lf 12685058221) (lf 100066161770526) (lf 12685058221) (lf 12685058221)) (node (lf 48933972287513) (lf 16845684774) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 25840603750411) (lf 3391789) (lf 129752305074196) (lf 25840603750411)) (node (lf 59926672416805) (lf 12080144436) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297))) (node (node (lf 46731190509587) (lf 3539285) (lf 96768029491236) (lf 46731190509587)) (node (lf 12953460881) (lf 17046683715) (lf 12953460881) (lf 12953460881)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 4630618117) (lf 16443416757) (lf 792708307113869320) (lf 4630618117)) (node (lf 237595) (lf 1008885487811190800) (lf 9076590807967389319204) (lf 237595)) (node (lf 12416639129) (lf 6346391615862070296604) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045637) (lf 1130494775867523092) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 1138699) (lf 3178761) (lf 1062926485121859596) (lf 1138699)) (node (lf 11745419399) (lf 963859941058854942) (lf 8707746009480191049784) (lf 11745419399)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 1810643) (lf 16846225512) (lf 1810643) (lf 1810643))) (node (node (lf 10671480971) (lf 3359031) (lf 8707655917696434176020) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 900825489529700416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 109963377180726) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 882806692436803640) (lf 942187) (lf 942187))) (node (node (lf 117110136316053) (lf 3408225) (lf 11140792358) (lf 117110136316053)) (node (lf 29140480991253) (lf 6641530507245635469328) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323533) (lf 1130538755527983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 1130533264412213352) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1006706695) (lf 16577781975) (lf 1044909887320686600) (lf 1006706695)) (node (lf 990878240020267148) (lf 900803493190197272) (lf 8707908128071660404772) (lf 990878240020267148)) (node (lf 417835) (lf 7527082315773431414812) (lf 417835) (lf 417835)) (node (lf 1098995421161226388) (lf 1130534358286712852) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 42334217674757) (lf 3490067) (lf 134149948997646) (lf 42334217674757)) (node (lf 12416589989) (lf 900827139401121836) (lf 1044943972181147718) (lf 12416589989)) (node (lf 106115624304824) (lf 7822338316140471222316) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321741) (lf 1130512369127571492) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398541) (lf 3375425) (lf 10067050518) (lf 44533509398541)) (node (lf 91276186993368266130636814) (lf 954873085252239432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933703852041) (lf 139650862661696) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650327047) (lf 3195245) (lf 107764488110136) (lf 30238650327047)) (node (lf 134702859460757) (lf 6715398548333900709904) (lf 134702859460757) (lf 134702859460757)) (node (lf 14966988943) (lf 936833944040112140) (lf 14966988943) (lf 14966988943)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13355835527) (lf 16510681272) (lf 8707538819708075819020) (lf 13355835527)) (node (lf 8191210140077751713934) (lf 810737553593761820) (lf 7674674293757002055728) (lf 8191210140077751713934)) (node (lf 2056347) (lf 123155772080156) (lf 2056347) (lf 2056347)) (node (lf 135804116164759) (lf 891797948437413910) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 112711552868493) (lf 3473695) (lf 8707745986390446866446) (lf 112711552868493)) (node (lf 1400875) (lf 963865988708352046) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 9371810776238875213870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 936839992360697894) (lf 6510338135) (lf 6510338135))) (node (node (lf 936828446616682632) (lf 3375433) (lf 747680007421476886) (lf 936828446616682632)) (node (lf 35737416622125) (lf 1008922871206674499) (lf 35737416622125) (lf 35737416622125)) (node (lf 936859236700815496) (lf 139653010145376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 135253084520516) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 109960827043856) (lf 65424633258023) (lf 65424633258023)) (node (lf 44535388905489) (lf 10403037198) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999)))))) (node (node (node (node (node (lf 155653) (lf 13503584176538450182190) (lf 6124994647185017716744) (lf 155653)) (node (lf 7896026205551422750854) (lf 3416479) (lf 130855172161606) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 123154966773776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1513262256791027728) (lf 792718756098211854) (lf 1513262256791027728) (lf 1513262256791027728))) (node (node (lf 1122313) (lf 958573) (lf 107761535320076) (lf 1122313)) (node (lf 1368227) (lf 900805692213452828) (lf 9076626843361478115376) (lf 1368227)) (node (lf 4362575901) (lf 7527046288075924013086) (lf 4362575901) (lf 4362575901)) (node (lf 1108003719927611542) (lf 137998776336406) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 6346382602072256233604) (lf 3227941) (lf 6051207677487115059220) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 819754099167117364) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 116559910174766) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523603999) (lf 1130531060959739942) (lf 8523603999) (lf 8523603999))) (node (node (lf 1204243) (lf 3457357) (lf 9076590800270807924758) (lf 1204243)) (node (lf 1369129474381430800) (lf 14362001443) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7181279307) (lf 698139315229851656) (lf 7181279307) (lf 7181279307)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 1597579) (lf 16577880243) (lf 129751499767816) (lf 1597579)) (node (lf 10330573028832560971784) (lf 878296495001272336) (lf 135256305746036) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 98966247473176) (lf 35737953542169) (lf 35737953542169)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059))) (node (node (lf 13490004103) (lf 3187075) (lf 9002749775282748817420) (lf 13490004103)) (node (lf 125906229502117) (lf 810734798842003486) (lf 9076734929752535203888) (lf 125906229502117)) (node (lf 4362592311) (lf 7896161313535881281566) (lf 4362592311) (lf 4362592311)) (node (lf 12691792317210304249880) (lf 12349300792) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9961448981879765196806) (lf 3408175) (lf 6493992585651732906004) (lf 9961448981879765196806)) (node (lf 90673421238059478307651620) (lf 900819985864613942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027664485213765386246) (lf 112162266251316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709958095056) (lf 96767425839152) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 83418980840614172431630340) (lf 3178841) (lf 11006574628) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 6420151563962208682000) (lf 3691405331) (lf 3691405331)) (node (lf 100344827885064449117683724) (lf 1130517864806744072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 1098992668690514000) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 10000343173) (lf 69826975260727) (lf 7674674271766769500168) (lf 10000343173)) (node (lf 1269907) (lf 1144003925214478352) (lf 8781478931584518651940) (lf 1269907)) (node (lf 12953526453) (lf 6641602571436743295004) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726246480931749908) (lf 882790749048438804) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 11476787339) (lf 3326217) (lf 90169483231246) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 10603749406) (lf 936856480538820676) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 16375832692) (lf 1827019) (lf 1827019))) (node (node (lf 11745353871) (lf 3178809) (lf 8560181044298291658772) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 954868679756505152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 1130517868027969592) (lf 1876163) (lf 1876163))) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 135251071254566) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 6346391609265000529936) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 10403020812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241481) (lf 1108013062084804712) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2617368583) (lf 140204310323383) (lf 6493893502061884063756) (lf 2617368583)) (node (lf 10551816850382935736334) (lf 10939990040) (lf 792724799788285990) (lf 10551816850382935736334)) (node (lf 1548443) (lf 7527136358968959959068) (lf 1548443) (lf 1548443)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 86321394720907) (lf 3424537) (lf 7305649321597894688782) (lf 86321394720907)) (node (lf 15637717129) (lf 11544059948) (lf 1071986461069115480) (lf 15637717129)) (node (lf 581699) (lf 123156845821996) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035389090457605750792) (lf 3178821) (lf 6125057705276382412822) (lf 10035389090457605750792)) (node (lf 97318524477583) (lf 1144024267454660680) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 139651399532616) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 107762542116932) (lf 7047258149) (lf 7047258149))) (node (node (lf 118207768879251) (lf 3285391) (lf 129754720993336) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7379508356586416799760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040845511) (lf 1062934733606715404) (lf 16040845511) (lf 16040845511)) (node (lf 59930162339885) (lf 7231754255613330292744) (lf 59930162339885) (lf 59930162339885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114718439) (lf 7674521149379438624776) (lf 77978150488493595035746308)) (node (lf 48929945346069) (lf 3383707) (lf 127557308317776) (lf 48929945346069)) (node (lf 135802102669463) (lf 85772107743256) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 1130511268139532302) (lf 15101206729) (lf 15101206729))) (node (node (lf 40133852274697) (lf 14093884494345342271550) (lf 127552744914956) (lf 40133852274697)) (node (lf 29140078338053) (lf 918841536836894748) (lf 8560172052492199690288) (lf 29140078338053)) (node (lf 499765) (lf 7379481342685233922078) (lf 499765) (lf 499765)) (node (lf 48934106603593) (lf 1130534358420930582) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7527046286980775231620) (lf 3162407) (lf 91269397528596) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 900818886352986164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 123156980039726) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375))) (node (node (lf 12013707411) (lf 3244369) (lf 9002839852772854530070) (lf 12013707411)) (node (lf 97318524526737) (lf 15033172003) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925323) (lf 738675560167014408) (lf 1925323) (lf 1925323)) (node (lf 7986815079) (lf 1071965573368102982) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 1089541) (lf 64329148440629) (lf 6494001586253917896712) (lf 1089541)) (node (lf 828746454143238280) (lf 864780748316999696) (lf 747687704002871332) (lf 828746454143238280)) (node (lf 106115288719541) (lf 109961363914776) (lf 106115288719541) (lf 106115288719541)) (node (lf 16309182611) (lf 1130538755930636302) (lf 16309182611) (lf 16309182611))) (node (node (lf 110511187370117) (lf 3285391) (lf 792710506137124876) (lf 110511187370117)) (node (lf 56628540203047) (lf 864777994370547742) (lf 1098975073886994480) (lf 56628540203047)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 761883) (lf 13288824902) (lf 761883) (lf 761883))) (node (node (lf 87420906365063) (lf 3211569) (lf 9002758786880050085908) (lf 87420906365063)) (node (lf 97318390292621) (lf 954870335600754742) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512007) (lf 139650057355316) (lf 13490512007) (lf 13490512007)) (node (lf 15101296848) (lf 1062946279485440048) (lf 15101296848) (lf 15101296848))) (node (node (lf 99516339626131) (lf 3359067) (lf 134151425392676) (lf 99516339626131)) (node (lf 12282388627) (lf 7526956208386795044880) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 1130531058946473992) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 138004547862616) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 11074117765) (lf 13798700558169410289718) (lf 8707745983091911983112) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 734173610880778264) (lf 8560172045895129923620) (lf 10478164980977407000588)) (node (lf 12953526425) (lf 7527046286976412385308) (lf 12953526425) (lf 12953526425)) (node (lf 134705007206597) (lf 1130517865612050452) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 24740957888523) (lf 3162383) (lf 107761669537806) (lf 24740957888523)) (node (lf 15637733541) (lf 783720904101576748) (lf 9076734940747651481668) (lf 15637733541)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 16846340214) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854093) (lf 3359035) (lf 90170020102166) (lf 26939175854093)) (node (lf 26941189316623) (lf 12885450816) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852101) (lf 109964048269376) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 1130531062167699512) (lf 1892547) (lf 1892547))) (node (node (lf 7822230220957885309060) (lf 3211625) (lf 114361021104176) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 7526983229984559317008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 1099008061853302892) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4765048839) (lf 16577896633) (lf 6051198665889813790732) (lf 4765048839)) (node (lf 86441664369572064459407374) (lf 1143997876692082712) (lf 882796792335859750) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 7822320292945868685340) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151174) (lf 792718756635082774) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112710479093899) (lf 3440925) (lf 9076536752677232869390) (lf 112710479093899)) (node (lf 15637880969) (lf 878301994572759086) (lf 15637880969) (lf 15637880969)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 1130500274633703462) (lf 15101305045) (lf 15101305045))) (node (node (lf 114908697059469) (lf 3342661) (lf 7305649325995941199894) (lf 114908697059469)) (node (lf 131403384938639) (lf 954875276826345539) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 1062957274601717828) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615582834823) (lf 3539315) (lf 108864805060676) (lf 100615582834823)) (node (lf 31339772796967) (lf 7379517363785671557136) (lf 31339772796967) (lf 31339772796967)) (node (lf 999913480043151502) (lf 1130537656284774412) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307497500845) (lf 8707493781512778776584) (lf 130307497500845) (lf 130307497500845))))) (node (node (node (node (lf 1335429) (lf 1144045712696983726) (lf 91268592222216) (lf 1335429)) (node (lf 31337759285257) (lf 107214463729699) (lf 15838576728) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 6641602569237720039448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 1130517865209397262) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 9740205143286557491204) (lf 1148555360443678910) (lf 6125057699778824273932) (lf 9740205143286557491204)) (node (lf 10773348927598900822020) (lf 10940022812) (lf 9076680886557006659632) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 98966650126366) (lf 12953559221) (lf 12953559221)) (node (lf 48934106505241) (lf 11007123492) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 25839664226315) (lf 3309863) (lf 108861583835156) (lf 25839664226315)) (node (lf 59926672416811) (lf 963877534721294388) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 1062931982679998486) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1144037461594194016) (lf 12953460909) (lf 12953460909)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 4630585349) (lf 16443662517) (lf 7231916385199915925512) (lf 4630585349)) (node (lf 101165338640520) (lf 918813493921341456) (lf 792723700276658212) (lf 101165338640520)) (node (lf 12953526455) (lf 117657945423896) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610181) (lf 16845537300) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 13490069641) (lf 3482023) (lf 882782498684698636) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 918821190502998046) (lf 9076843016143592292400) (lf 10847144912192639614982)) (node (lf 8523341871) (lf 7379481350381815316524) (lf 8523341871) (lf 8523341871)) (node (lf 679963) (lf 1269848) (lf 679963) (lf 679963))) (node (node (lf 10671497359) (lf 3424565) (lf 7305703368091958116372) (lf 10671497359)) (node (lf 103915728511117) (lf 12215148598) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 8265006136212335362102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 1130537658700693552) (lf 827427) (lf 827427))) (node (node (lf 117108525703317) (lf 3539291) (lf 107763280150566) (lf 117108525703317)) (node (lf 1482805) (lf 5829873768000938803216) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 1130534357481406472) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 138005084799064) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13221798021) (lf 17114783975) (lf 936823495189987336) (lf 13221798021)) (node (lf 103914386137229) (lf 819744752580083736) (lf 1062939679261392932) (lf 103914386137229)) (node (lf 499763) (lf 8264925057125391384604) (lf 499763) (lf 499763)) (node (lf 1098999269653364932) (lf 1062934734143586324) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 42333143965709) (lf 3457297) (lf 127552879132686) (lf 42333143965709)) (node (lf 12416508041) (lf 819749701120606252) (lf 1107993268392230980) (lf 12416508041)) (node (lf 106115557171377) (lf 7822320301741961707564) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224371956932425629850) (lf 1130504672546062372) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44533509398543) (lf 3506491) (lf 107762206408726) (lf 44533509398543)) (node (lf 61026049810471) (lf 918844280247222307) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 116561118134336) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 1098979474550980664) (lf 1925283) (lf 1925283))) (node (node (lf 47832447000599) (lf 3342697) (lf 130853695766576) (lf 47832447000599)) (node (lf 101716973625493) (lf 7379472327789397770256) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966988999) (lf 882790748511567884) (lf 14966988999) (lf 14966988999)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 13355786375) (lf 135256306679992) (lf 6051207673089068548108) (lf 13355786375)) (node (lf 999886538786652302) (lf 878296495806578716) (lf 8707908129171172032550) (lf 999886538786652302)) (node (lf 2056371) (lf 116558702215196) (lf 2056371) (lf 2056371)) (node (lf 103367511432038389123694614) (lf 1130504671606538262) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 112709673787525) (lf 3359007) (lf 8560081961807954444302) (lf 112709673787525)) (node (lf 1044936279761125512) (lf 918829992434565166) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 9371765740242601426990) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 1130511269750145062) (lf 14832803997) (lf 14832803997))) (node (node (lf 114910844559501) (lf 3260743) (lf 9076536757075279380502) (lf 114910844559501)) (node (lf 8781505959783715651726) (lf 13691805772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 139652204838996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1098986071620747332) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985488007) (lf 3228023) (lf 129755526299716) (lf 100615985488007)) (node (lf 65424767508519) (lf 105562780467216) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978770662473870) (lf 1130484879860072462) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307833036972) (lf 6493893499862860808200) (lf 130307833036972) (lf 130307833036972))))) (node (node (node (node (lf 1335431) (lf 16577896691) (lf 108860778528776) (lf 1335431)) (node (lf 10330428896601853558792) (lf 878285499884830736) (lf 135255500439656) (lf 10330428896601853558792)) (node (lf 1515577) (lf 6641611576436974796824) (lf 1515577) (lf 1515577)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571))) (node (node (lf 9731907719) (lf 1040481) (lf 738667310608580620) (lf 9731907719)) (node (lf 12148056197) (lf 774708756708950046) (lf 8707755012281399296048) (lf 12148056197)) (node (lf 12685058205) (lf 105563719991326) (lf 12685058205) (lf 12685058205)) (node (lf 53332287234073) (lf 11811553307) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 25840603750407) (lf 3457325) (lf 130851816718356) (lf 25840603750407)) (node (lf 59926672416781) (lf 13087703092) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338137) (lf 891809493645049904) (lf 6510338137) (lf 6510338137))) (node (node (lf 29139004497941) (lf 3359063) (lf 101166076067876) (lf 29139004497941)) (node (lf 864788446912544912) (lf 17047249022) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 2483200005) (lf 134705544077493) (lf 8707655911099364409352) (lf 2483200005)) (node (lf 253979) (lf 9663963152) (lf 7231952429390097743908) (lf 253979)) (node (lf 1515703) (lf 7526983236581629083676) (lf 1515703) (lf 1515703)) (node (lf 64327135043605) (lf 792718756500865044) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1006739467) (lf 3211529) (lf 6051198666989325418510) (lf 1006739467)) (node (lf 15503581351) (lf 963857187447791646) (lf 936849883469054008) (lf 15503581351)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 15838961772) (lf 1810635) (lf 1810635))) (node (node (lf 11745222795) (lf 3408183) (lf 7305793440084505690132) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 900827140743299136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 7896125297933001785398) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 1130511270958104632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516339626117) (lf 3440993) (lf 127554489745446) (lf 99516339626117)) (node (lf 64324987412517) (lf 6715317483540607893520) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 698136016963354636) (lf 130306960629957) (lf 130306960629957)) (node (lf 197919140266056) (lf 1071984265065775208) (lf 197919140266056) (lf 197919140266056)))) (node (node (node (lf 1543577607) (lf 16577781943) (lf 1062924286098604040) (lf 1543577607)) (node (lf 990895282651873428) (lf 918823944382414872) (lf 8781695104366632828964) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 98966515908636) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9003002017000365523092) (lf 1098963531162615828) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42334217805837) (lf 3277077) (lf 135249460641806) (lf 42334217805837)) (node (lf 11879620745) (lf 918828892922937388) (lf 1044949469739286608) (lf 11879620745)) (node (lf 106115624304816) (lf 7896125292435443646508) (lf 106115624304816) (lf 106115624304816)) (node (lf 794717) (lf 90170356072484) (lf 794717) (lf 794717))) (node (node (lf 44533509398537) (lf 3408193) (lf 127553416003606) (lf 44533509398537)) (node (lf 91277957943850287122169894) (lf 963880284506996808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069))) (node (node (lf 47832447049751) (lf 3244397) (lf 108863999754296) (lf 47832447049751)) (node (lf 134702322458773) (lf 7379481334988652527632) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040730767) (lf 85221547114508) (lf 16040730767) (lf 16040730767)) (node (lf 7315742797) (lf 76974940848136) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 11208417415) (lf 16376463544) (lf 90169349013516) (lf 11208417415)) (node (lf 1335331) (lf 819744752848519196) (lf 828759094365454384) (lf 1335331)) (node (lf 9224227824150015983770) (lf 139648446742556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 95118293049477) (lf 3490079) (lf 1062927584633487374) (lf 95118293049477)) (node (lf 3154485291) (lf 1008901984982138926) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 1130517866820010022) (lf 8523620447) (lf 8523620447))) (node (node (lf 7674638247921714299016) (lf 3408201) (lf 6789194535126662774806) (lf 7674638247921714299016)) (node (lf 26941189365777) (lf 14228414548) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 698134917183275016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 936857584546742342) (lf 15906676933) (lf 15906676933))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 114362497499206) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 9371846788543219826704) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395921) (lf 16845488142) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291503) (lf 6493920521460625080328) (lf 69826438291503) (lf 69826438291503)))))) (node (node (node (node (node (lf 90119) (lf 17114718443) (lf 6493929528659879837704) (lf 90119)) (node (lf 1253401) (lf 3441021) (lf 134153707094086) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 139647641436176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027432137) (lf 828747553117241358) (lf 14027432137) (lf 14027432137))) (node (node (lf 13745036271623) (lf 1711431637323710524) (lf 108861046964236) (lf 13745036271623)) (node (lf 1400995) (lf 900827138327379996) (lf 7305793455477668479024) (lf 1400995)) (node (lf 532541) (lf 7895981169550786134046) (lf 532541) (lf 532541)) (node (lf 1108007568553853078) (lf 1044920335768289302) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 7526974222789667537028) (lf 3260709) (lf 6789077440436839301140) (lf 7526974222789667537028)) (node (lf 11745452171) (lf 819754092724666420) (lf 11745452171) (lf 11745452171)) (node (lf 125908377215173) (lf 9371900848231422787630) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321431) (lf 1062940781927301158) (lf 15101321431) (lf 15101321431))) (node (node (lf 1543675923) (lf 3490125) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 1369129474381414416) (lf 14362632278) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1679563) (lf 1130485978969063432) (lf 1679563) (lf 1679563)) (node (lf 9003074085041038983332) (lf 1130531063107223622) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 1335443) (lf 9224480056519836713138) (lf 134149546344456) (lf 1335443)) (node (lf 84122774184073) (lf 783715955024183312) (lf 6789149506826970382372) (lf 84122774184073)) (node (lf 1405154423445291032) (lf 100065759117336) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14295916691) (lf 1098963530759962638) (lf 14295916691) (lf 14295916691))) (node (node (lf 84122371432581) (lf 3195139) (lf 9076536751577721241612) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 819744752982736926) (lf 1044931877553242160) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 16845832248) (lf 778333) (lf 778333))) (node (node (lf 87420906365067) (lf 3457327) (lf 6789140490831622602772) (lf 87420906365067)) (node (lf 90673421184014633310388236) (lf 900827140072210486) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736542807803314182) (lf 116560312827956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101313244) (lf 138000521166896) (lf 15101313244) (lf 15101313244))) (node (node (lf 86321931657363) (lf 3211609) (lf 127554355527716) (lf 86321931657363)) (node (lf 12282405043) (lf 6641512492847125954576) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 85221278679048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1130538760359821392) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 11074084997) (lf 69826975031351) (lf 7674728314962298044424) (lf 11074084997)) (node (lf 1269899) (lf 1143993478645571600) (lf 9076626836764408348708) (lf 1269899)) (node (lf 12416622745) (lf 6715389547731715719196) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 891797948303196180) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 13624270987) (lf 3195149) (lf 91268994875406) (lf 13624270987)) (node (lf 11879637157) (lf 13087522846) (lf 8560226106682844512324) (lf 11879637157)) (node (lf 12819226783) (lf 7527091331768779194412) (lf 12819226783) (lf 12819226783)) (node (lf 2056415) (lf 16846323828) (lf 2056415) (lf 2056415))) (node (node (lf 6420178585566483398790) (lf 3211577) (lf 1044916484390453268) (lf 6420178585566483398790)) (node (lf 1433647) (lf 1008911880586788928) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 101165472350264) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957885309074) (lf 3228003) (lf 101166881374256) (lf 7822230220957885309074)) (node (lf 64325524299813) (lf 6420178585559972954128) (lf 64325524299813) (lf 64325524299813)) (node (lf 8707800064226900869260) (lf 16845471756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908965) (lf 1130538761970434152) (lf 1908965) (lf 1908965)))) (node (node (node (lf 4764852231) (lf 140204310192311) (lf 7674485122781442850828) (lf 4764852231)) (node (lf 10551960982613777399830) (lf 10201096216) (lf 8560081975002093977638) (lf 10551960982613777399830)) (node (lf 2056381) (lf 7822284264148849655836) (lf 2056381) (lf 2056381)) (node (lf 48934106488855) (lf 1130493676490096662) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 95117487743115) (lf 3490073) (lf 738668410120208398) (lf 95117487743115)) (node (lf 12416589961) (lf 11543273516) (lf 1099008059235991640) (lf 12416589961)) (node (lf 614467) (lf 139649520484396) (lf 614467) (lf 614467)) (node (lf 761933) (lf 1098968479434702884) (lf 761933) (lf 761933))) (node (node (lf 10035389090457605734408) (lf 3195205) (lf 6493992586751244533782) (lf 10035389090457605734408)) (node (lf 131403519221927) (lf 1144024264971190339) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 138001863344196) (lf 7852630117) (lf 7852630117))) (node (node (lf 87421443301511) (lf 3309935) (lf 130854232637496) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7527082309176361648144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966907023) (lf 1071941932861472780) (lf 14966907023) (lf 14966907023)) (node (lf 7315497005) (lf 7305541231908302716936) (lf 7315497005) (lf 7315497005))))) (node (node (node (node (lf 1106053) (lf 140203773452463) (lf 675614716802023432) (lf 1106053)) (node (lf 31337759301641) (lf 3441023) (lf 130855843250256) (lf 31337759301641)) (node (lf 135801968418967) (lf 7379409281792660979736) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027399313) (lf 891797947900542990) (lf 14027399313) (lf 14027399313))) (node (node (lf 9739988966106397196292) (lf 140204310388959) (lf 129751768203276) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 954852741669879836) (lf 8707746005082144538672) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603545) (lf 1098963531296833558) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7527046286980976582788) (lf 3211559) (lf 96766955749396) (lf 7527046286980976582788)) (node (lf 1417261) (lf 900827139937992756) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 139649654702126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827031) (lf 1098969578946330662) (lf 1827031) (lf 1827031))) (node (node (lf 14161191059) (lf 3293521) (lf 882787996242837526) (lf 14161191059)) (node (lf 12953460911) (lf 15033720928) (lf 12953460911) (lf 12953460911)) (node (lf 1663115) (lf 747682759421771784) (lf 1663115) (lf 1663115)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 872488965) (lf 7852433461) (lf 7305658325498614562824) (lf 872488965)) (node (lf 84122707067016) (lf 878307490117713936) (lf 8560036937906308562980) (lf 84122707067016)) (node (lf 12416639157) (lf 112160387203096) (lf 12416639157) (lf 12416639157)) (node (lf 8929188018558074372242) (lf 698140415546802196) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 13490004101) (lf 3293443) (lf 7231952416195958210572) (lf 13490004101)) (node (lf 10846928735012479320070) (lf 900809546275553310) (lf 1107982273275953200) (lf 10846928735012479320070)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 778323) (lf 16845946950) (lf 778323) (lf 778323))) (node (node (lf 96216999387271) (lf 3244337) (lf 9076545763175022510100) (lf 96216999387271)) (node (lf 95119232770189) (lf 963870381587324982) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1130533260654116912) (lf 843877) (lf 843877))) (node (node (lf 117108525670547) (lf 3391835) (lf 135250937036836) (lf 117108525670547)) (node (lf 16308953267) (lf 7822104113566684741648) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 1062934733338279944) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 130852286480472) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 13221601413) (lf 17114783987) (lf 7674737322161552801800) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 774708756306296856) (lf 891802892078989348) (lf 10478164998020038606868)) (node (lf 1581241) (lf 7895981168451274506268) (lf 1581241) (lf 1581241)) (node (lf 121510330671253) (lf 85222083985428) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 42333143932939) (lf 3244303) (lf 108861181181966) (lf 42333143932939)) (node (lf 12416589991) (lf 878297596391964716) (lf 1044942872669519940) (lf 12416589991)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898509) (lf 3391803) (lf 91269531746326) (lf 44531361898509)) (node (lf 61026184060967) (lf 13087801408) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3228009) (lf 11811881008) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 86871082516496) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027415751) (lf 792718755963994124) (lf 14027415751) (lf 14027415751)) (node (lf 13355938164705535279146) (lf 1130537662727225452) (lf 13355938164705535279146) (lf 13355938164705535279146)))) (node (node (node (lf 9597689991) (lf 16577798329) (lf 6493920523659648335884) (lf 9597689991)) (node (lf 105014031999119) (lf 734173611149213724) (lf 8707745999584586399782) (lf 105014031999119)) (node (lf 2056383) (lf 109961632350236) (lf 2056383) (lf 2056383)) (node (lf 103366625961301253300994070) (lf 1130500273559961622) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 112711552835723) (lf 3473693) (lf 747675609374965774) (lf 112711552835723)) (node (lf 828759099600830600) (lf 864786796906020910) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316511015049) (lf 3162439) (lf 738672808166719510) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 1008918473160097859) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 139651667968076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517))) (node (node (lf 118207768879239) (lf 3195253) (lf 114362363281476) (lf 118207768879239)) (node (lf 65424767508531) (lf 7527091316375616405520) (lf 65424767508531) (lf 65424767508531)) (node (lf 1071971074081079438) (lf 1107970729880502284) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307833233612) (lf 8781280757807751200776) (lf 130307833233612) (lf 130307833233612))))) (node (node (node (node (lf 1597573) (lf 1990771) (lf 96766150443016) (lf 1597573)) (node (lf 48929945329673) (lf 684626310546522128) (lf 15972810840) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 7379472332187444281368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 85221681332238) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 9740205143287027277830) (lf 1148555360443547838) (lf 6789140486433576091660) (lf 9740205143287027277830)) (node (lf 12148121765) (lf 10469531676) (lf 7674737344151785357360) (lf 12148121765)) (node (lf 12953559213) (lf 9371756724247253647390) (lf 12953559213) (lf 12953559213)) (node (lf 53332287332425) (lf 16845668388) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 25839664226311) (lf 3326247) (lf 9932832788) (lf 25839664226311)) (node (lf 59926403964965) (lf 1008905279020490804) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 1130504673351368752) (lf 1826975) (lf 1826975))) (node (node (lf 1220629) (lf 3473749) (lf 1098960780235833366) (lf 1220629)) (node (lf 11879686289) (lf 1144037459110920259) (lf 11879686289) (lf 11879686289)) (node (lf 42336231399437) (lf 828747552714588168) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 114359611883600) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1409392645) (lf 16443547861) (lf 7305703361494888349704) (lf 1409392645)) (node (lf 101165338624136) (lf 918841536031588368) (lf 8560081973902582349860) (lf 101165338624136)) (node (lf 106115288719513) (lf 123155503644696) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972254741) (lf 738675560972320788) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 13490135177) (lf 3514795) (lf 8707745985290935238668) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 954852741804097566) (lf 7674728341350577111096) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 7527055302971760164908) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955020955674) (lf 2056280) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11745239183) (lf 3506485) (lf 7674638249566820237332) (lf 11745239183)) (node (lf 130304007577741) (lf 12214362166) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 942183) (lf 1107982275759226928) (lf 942183) (lf 942183))) (node (node (lf 99516071190661) (lf 3318163) (lf 108862791794726) (lf 99516071190661)) (node (lf 31339638579237) (lf 6346382602065745772560) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 1098963530357309448) (lf 114912724033677) (lf 114912724033677)) (node (lf 197919140266084) (lf 138005219033176) (lf 197919140266084) (lf 197919140266084)))) (node (node (node (lf 7231862348606289805445) (lf 17114783959) (lf 8560226073697495678984) (lf 7231862348606289805445)) (node (lf 121506572181645) (lf 819738699561877528) (lf 1071946878650351652) (lf 121506572181645)) (node (lf 499755) (lf 95667980976156) (lf 499755) (lf 499755)) (node (lf 990909030104334484) (lf 1130533258775068692) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 42334217707533) (lf 3490065) (lf 129751902421006) (lf 42334217707533)) (node (lf 15637880999) (lf 864785690951942188) (lf 936857580050448454) (lf 15637880999)) (node (lf 869299194305118384) (lf 109962706092076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810525) (lf 882795697320525860) (lf 1810525) (lf 1810525))) (node (node (lf 26939175837705) (lf 3522875) (lf 108861718052886) (lf 26939175837705)) (node (lf 34637770711055) (lf 918844280247222339) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 117660629778496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1130537659237564472) (lf 1990851) (lf 1990851))) (node (node (lf 30238650327059) (lf 3506539) (lf 134152230699056) (lf 30238650327059)) (node (lf 134702591025317) (lf 7527046280379342618640) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730823) (lf 891797947766325260) (lf 16040730823) (lf 16040730823)) (node (lf 16040943787) (lf 1130538762775740532) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 10134610055) (lf 16510779576) (lf 6789077436038792790028) (lf 10134610055)) (node (lf 999903581552459926) (lf 783715955829489692) (lf 7231952435987167510576) (lf 999903581552459926)) (node (lf 1400987) (lf 8265105201110486532124) (lf 1400987) (lf 1400987)) (node (lf 135804116164807) (lf 882790749182656534) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 95118293082253) (lf 3408159) (lf 828740402667782158) (lf 95118293082253)) (node (lf 1044936280432230536) (lf 918841538044854318) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412128261) (lf 8265006131814288850990) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832738461) (lf 891803996086911014) (lf 14832738461) (lf 14832738461))) (node (node (lf 114910844559497) (lf 3293511) (lf 6494001593950499291158) (lf 114910844559497)) (node (lf 8781505959783715618958) (lf 1144026466477916236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 123159664394326) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477))) (node (node (lf 118208171532423) (lf 3252619) (lf 130855037943876) (lf 118208171532423)) (node (lf 65424767508503) (lf 7527172381168909221904) (lf 65424767508503) (lf 65424767508503)) (node (lf 1712209) (lf 698140415144149006) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 7674485120582419595272) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1597575) (lf 16443662547) (lf 114358336749576) (lf 1597575)) (node (lf 10330573011789929414664) (lf 878287698908119056) (lf 134156257230956) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 7379481339386699038744) (lf 35737953558581) (lf 35737953558581)) (node (lf 7718215763) (lf 1062934733740933134) (lf 7718215763) (lf 7718215763))) (node (node (lf 110510650499207) (lf 1040449) (lf 8560027917512914272268) (lf 110510650499207)) (node (lf 15369412773) (lf 774706001822973982) (lf 9002902917461288992816) (lf 15369412773)) (node (lf 12684992669) (lf 109961766567966) (lf 12684992669) (lf 12684992669)) (node (lf 12691792317210438565960) (lf 11812429872) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 81604190059559036492267526) (lf 3506477) (lf 134150351650836) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 1144013272338382900) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1130512369932877872) (lf 6510288977) (lf 6510288977))) (node (node (lf 46731190542357) (lf 3408215) (lf 107763145932836) (lf 46731190542357)) (node (lf 1466419) (lf 5756068777307456864272) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 891797947497889800) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1062963871671484496) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 4630683653) (lf 1103514964915290292) (lf 8781442887394336833544) (lf 4630683653)) (node (lf 221203) (lf 10939924496) (lf 7305739405685070168100) (lf 221203)) (node (lf 12416639129) (lf 8264852999531353325596) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 1130500273425743892) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9597722763) (lf 3227913) (lf 82472901722126) (lf 9597722763)) (node (lf 12282290311) (lf 1008895937332641822) (lf 8707800052675719594040) (lf 12282290311)) (node (lf 17114341567) (lf 7527082324569524437036) (lf 17114341567) (lf 17114341567)) (node (lf 2056413) (lf 16846258284) (lf 2056413) (lf 2056413))) (node (node (lf 96217938911367) (lf 3424567) (lf 882786896731209748) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 918839888039215168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 112162400469046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 891813891691561016) (lf 1892581) (lf 1892581))) (node (node (lf 117108525670533) (lf 3490145) (lf 129753513033766) (lf 117108525670533)) (node (lf 33538930286629) (lf 7379400270195359711248) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 698139315498287116) (lf 130305886822541) (lf 130305886822541)) (node (lf 197919140249672) (lf 1130534363923857512) (lf 197919140249672) (lf 197919140249672)))) (node (node (node (lf 2617319431) (lf 16577650871) (lf 8707908112678497615880) (lf 2617319431)) (node (lf 990895282651873420) (lf 918817891968114712) (lf 9076843009546522525732) (lf 990895282651873420)) (node (lf 1564861) (lf 7527091322972686172188) (lf 1564861) (lf 1564861)) (node (lf 1098999269653250196) (lf 1130538756333289492) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 80999653353768227677749252) (lf 3162391) (lf 6125057700878335901710) (lf 80999653353768227677749252)) (node (lf 15637815461) (lf 918841537910636588) (lf 1062963868517204048) (lf 15637815461)) (node (lf 106115624272048) (lf 112161729380396) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035244958226898321416) (lf 3440961) (lf 129752439291926) (lf 10035244958226898321416)) (node (lf 91277957943850287122169870) (lf 13423108168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437))) (node (node (lf 84023517546404981246148614) (lf 3309933) (lf 114361557975096) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 7527055287578597376016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040681671) (lf 137998105247756) (lf 16040681671) (lf 16040681671)) (node (lf 59930564993069) (lf 6124949611188743929864) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 13355901063) (lf 2089211) (lf 91268860657676) (lf 13355901063)) (node (lf 303139) (lf 819740898585133084) (lf 8560118009296671146032) (lf 303139)) (node (lf 1548349) (lf 6420241643651337650206) (lf 1548349) (lf 1548349)) (node (lf 1108007568553951430) (lf 936833944711200790) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 112710479093893) (lf 3522847) (lf 1071934784022446094) (lf 112710479093893)) (node (lf 3154468875) (lf 1008901980485607470) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115941660810297348) (lf 9371846805035894243374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 91269867700262) (lf 6510338079) (lf 6510338079))) (node (node (lf 936845489248256140) (lf 3375437) (lf 7231916392896497319958) (lf 936845489248256140)) (node (lf 35737416622097) (lf 14227767363) (lf 35737416622097) (lf 35737416622097)) (node (lf 1044945627757707400) (lf 1130480481410842632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676901) (lf 1130517868967493702) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551489900690) (lf 3219847) (lf 13288276038) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 112159850332176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750363153) (lf 738675560569667598) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648386740300103782) (lf 666607517547266056) (lf 1648386740300103782) (lf 1648386740300103782)))))))
set_option maxRecDepth 524288 in
private def p41064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ea503ca07132b27ec4ca53e38092146a9f0c75b1102208c36a53df801a24044fe88a289fb138c27e53dd92024f6e4fe896ea7b31b0436985c4a7af09fc1494bb180e202e25d4c06f00ea17b25d0cbb1175207745d0481f9102207a9eac4e30ec6153c27e53d3919224129e8c5870b894f3e3848724903f207c36a53cd87821d9401e8294a7971d8c2a987baa7930a0403483f305664f1e213890d13fa2512844d08902b605348685089a0c6055484453c583160712087c71909962262085c10b0022043a9e1c5fd02c54c7e261931ea7831bcc28185c4a77f21fc3888867112d4eb611e84af03a2099a9bec4bf26d721fc427889684ef090c13b45ab8e164d4a2d2c5a50d5616aa9a9c87f097e226299ec671241f22cc47c50cf9ab2138644f8d7a839b16344418715100e226423587d8838f071c00981cc89bf138422f84dea17f014c28b49c38c56176434048a9917a229e00688a9114d16be06185af0211239643f884f112e1b0c41348ad87164cf21b2c9fb11c90226264889a810f1ddc28a400980ba017c030805b029202240438157138642fc8679157239646dc1b288ad0f1200224a4c7650525002616992010012000416382cf234225248ee48ad80b20b4c90082850012000416782c523ba0b1c20891a124121d943c688aca17f056402e805b241e45642ec90bea41f0564030805b26a64df4868936b241d4df69a9805b0bb2175c86c53539386055c0ac80870112052402f805b00b200240009353239a43448dc836505a64d949068409058e1e2c8ef91a312931d94456c7bb139a274445488ad120625241498429061e13341ce535380be016c9d6935326fa0b4c2ec90d4a6a7017c02d935326fa1ed402c93650812104443d5353a75a022402f805b26fa0b3c1b287b10f6a13b402c93530a6a19f443d53538aca43349a982c721894ef621f887aa777131444a53b98c8e193436a53898f161ef2005c00b00024e229dbc6f30b914ed641d8878a76713b42b587a30a694ec61d38414a75f4e3c4a353a793fa272a4d4c8ad13521a829c1c24127054de60c58200913721fc44d520593ca25224e1c15700ba017c02d805907d648144e190bf229e45441b29364a40b0fac0ab81590112017c030805b00b2002400091fd219e472c8db8365050a0b1439f87490f121eac3d282c7240a48048d0876526a61eec9bc89cd1152240c149830f06424e9c90149c382b2017c02d89c323724df62ec90c693870fac0ab815900b601649b289c3239a0d9486849c380b20fac9b283470f6213b40ab81590112017c030805b275e4df42b285350e1e19f433c93690b9e17642eb90dd05a60e246fe8dfb21b2435436a85b31386435c3be87f8a75f0fac02c93650112016c9d6836706ca0b4c16390d921aa4d4c86253ad82ae0564030805b26d14e8e27593a2a75713ac141805500554ea631186d4a74f16d43f953a58e9a1cfc9d1c51d0c0e146a9d0c6310d414e7e3be85bd0a394e7637986d4a7374e4c3dd5399939627864fe89e0a72f173c2ea86790da94e567128e230da94e4e9c789cca7231e1402a851893871e4c00580090ebe1f343dd89cb114a270c4f0873d108a20024b5c9b712d54e3e4ff8902a71b18dc615538b80a20f740e453538f161d8c004800126a61eec06b890b93aa0a4c458c8b11215032612380c8a7131d8c3dd934309fd4e1e06a80d718a14e164f289a8a7071b542338260a7031bbc2c386090b894dfe14c802aa6df17642eb837491eb4dbc47a537da19a47241b291b4a6f721fc16287ab0f5e226a9bcd1ed26ca46d29bbc28505894dd60c581faa5fb1bc497e537386020e241ba5371893e09729b7ca0d13714db60df81af005506e60d581b90055097637a825ca6d717742f491fca6d3473486485d9239509e638b8243028a09e29aac24126a94d9e43f8715102622629b2c2850f620b129b1c49909b94d8624b84daa6bf25a4464c9f711914d4e3c5934693bb09049a948dd93ca237249cc9f713b922e645c8938a6bb27fc4b3535b801600043b487e909fa27744fb8968933b28344ce535991ae26ea48dca051235268e4e089a2916722cc4d05357934627044a153558dee4d4e24c825ea6a30e3c26c534f92d626dc484534d92ce27fc4d352ff8dee4bfa9a5c93513f623b29a4c7c910f5225643f8894a68f002c000876309fa4d163dd934392ce27fc4e653418fa21fc299fc93513f6281a99ec49709ad4cee22a8400a6730a1c144847ca66f2fec1c08cd6a64b129499248b5916a23540b148eb92ba235e50288ea916f22dc46b5335852e126c19d5333832609da519c4ef09e21b52518ca33146200aa998c61d0ce14cbe180849b08f94cb611d86eb049d4cae24e81b325e94ca612f825b093a0722993c35f08b61002992c3a108014c8e21d8234a64306ec11b531f848607a413b531d8f02146a98dc901263327f44865317914a270c39e492793d6249a491ca0d12454c560c5802aa627090c13c53118c461962987c29d05e9280e5028a02a61b256c985ca0d11e923f64e088fca613118420a530788824c1624a84d6a607126c19e53018e7a272c4fe89c2a5ff090408192fd893e097a97dc8b711e14be60b192f791d62814469425d848206d412e52f584820972979c23d0dfe12a413352f1816e08da977c7d908ee1b52976c58d0bd5) (ReplayFast.packedGroup 6 0x54fe21e81feaa7b207443442b58f220a04a9082b4868b163c36a433f867e118c1a2464d8d7a17c2323c04909da1e0434385190c9a191c2f9534da9064d34352531d8aa64c72a9dc8032a731cc43db5537817a048aa9ac03f263954ce3c6952128d154c635c93a78d7a17b2486c78f121a4e9ca2a54c58efa5312478c8f108ba27044aa552d831654b2a97c3b50391245e4ac891692df1aec33f490d85021394486896f056a14a41f58661040154b62088200a7df0a049c4834f27dd54ae2c385c8a7e30a041a793f0a7c71e3c9f15529899a10aaa93c78f2861549601f93cb26864c72a91d4092a434fb43dd551f8ec61e3ca19551d8b0e17aa3fcc6f70ff1264e5028992a63b138c3b1931caa370a1417a551980be1eeca7a9508aa2f23ac268550589ca5412a27c64f289d54561408359056513fe27184feaa270a0415a54d785021e44a6b549f850253041ac949eaa231e3ca03550f8296024aa12c07d050a1044a12550d8f1e149aa85c7310f71542601882170129541e09e802aaa0b199c2945485850252124d0c6b7134227ec4d855038f225282a80c0c30da953fe3b194fd8f161ee2a7dc157012553e63b09454a9ef1f443f7543d918a50f43dc54f5a87a2312044c813011153ce9fb808ea9e3179c36a54ef89da01fc33e8534a8cf01a4a3354ed899e10a24edc9ff13b517ce2c386d48bdf17bc36285f2a9d70fd49e39408919b27f446649e393ee278aa67c31d0ed21684a6754e9a7d60e0aa73c80313d3245c4ac89e8929b28344a6845c86c70d8c23e54a185025282a48c667292153963b980988a4b23144ac897909ca1492a48c4e50f3a5244a71c3f32945538602280b8a93701b4a4d94a28cbf217c20c465b8cb61aec32f54d580da5352a4dd49b122d537e42f86848a3713ac28d5491a92214a2a6ec123119e25caa6dc6f504b552de36586c50cfd259e4b389ff00da52da9f5d3eb12195366231836e91bf27f446f47358e6a1cbca6bc3f305695316275804f298953563cc94912811534e030949da93a0252a68c5870be150261409408934f259c31b89ff134e1a92a67c7cd0fd153361ec81c68fff222c3ff54cb8e9a1d3c01554c989ca0ff4a3e94a3292352444bb54c789da1dcc0278567298b16fc28c54c38f2a200aa60c7950a4d52fe4ff8967290552f6427875aa97701843cc54b98e5e4fa24e2c9ff138a1cf2a5bc971280552d6010810ca9670a0402f94098f36502204cc7d10fe5025e04b8001013152c6271803509fd52be1149378a95b1e749f454ab91ae23daa54c30908f94fce9f98966a94f09540e554a5806a520aa51c2810f3a0ad29fcc281041e0fcc9fc8096a9430d34159549f92ee5244159549d918a526e4ac89792805526602593c48f3313943cc86650a51525e26594958e3209da4eac9d5122d0cb619a832d08f9524e9ae8970a7c74f8c48b5491936e2452a47c8a512c9523619b85bf0211522e3af87baa9131eeca43d3db139552161a782b2a907138c3b6863509fd4f8e4ac89790a4d1a1e276856927c51a1634286c30d0d52063118682a8ff20743c0875aa63b18dc27f41df89d64c72002c05d03be001404a546987fa51a24eac95913aa1edaa3ec7990cd614a2a3dd45500c2274ca3cc095118726dc461441b8f5a01d429a4419883211a420d5477808605a4a1453cd84fe4f32a34c28128d151d610081ff002604d405c547385020fd415a93ed0f7951c648888cf93ee233aa37c013001e07eaa36c00f03f951ae14082b327ee0252a34c79100d20ad2a33c281030e082c1f982b503be244c470c9e511c1519630893ce87d3215c42c81fe87cb0fa423083e4a8c71c3c295867ea8c31bb44f9c7070e49212639e8849138a27fc4f9536789924d9aa2fc2032222085c8f04203842a086c88b41ff8406006c0ff53bb90b24eeaa2ec5870bd9516ea2d911723c2082c8ad545ba8b644441099102a8b708641069152a8b3062c0e154578dda1c923fcc02101da4ca23fac7f90e821fd248ec9eb123924864b18920a8ab1e3c3dd545385fa0d7aa28c785054d513e32486d4a89b02fc082544b827600aaa24c7fb0bd50b1626184c70589511e2758785054e06b40e0802b01da1472a22c4c10825510e3ac802aa883062c0fe543f8e7e1d0440a543d92b22752a1dc3d3038550e63be9340a86f1e44a1ac06d28671eeca18c8a513950a4e13f803906420a4aa17c18b0391242e3c787bb04fe0c8401c890aa85b02fc0a3542b8e1e1b52a14c0bf02114cce12193330da9509e14294258f5e0b12a11c6b90d7a17aaa10c4eb0dda1bbc28e541f872a507622784de8e5b0e5426e472b8e5a1ae4395495788ba258c4ab493f93f624faa0dc4eb0f02147437a865325e909e6263827884bf090412f5419889e135aa0bc4bb102950563868724a82716fc3f75411817e041aa07c2470482041aa06c625104d27be4ff89eea8170a1c181802aa7d301849f4540987ea0ad2a03c8bb114b22944b78526a80b00743ad54038f3a149e2728526a8031394036852893e3241c4f289f0a7ff119423b833aa7fb014c0e253fb850a1eac3ad53f9856a4fde98c88ba9fe3056c0ae8ff0a7eb024c481c90327e727fc45e49cf939e24be4fb892ea7e31ee49f7c2b327db4c644e5498f936e263a9f5c9fd12554fa6272852727cf024c9f2c96f13fa)) (q (ReplayFast.packedGroup 6 0x27fca4d90a727b6428c1f587a7139608044f2948b004e4294850948f8fa2271a4c7c14f131d41b64e987bc919f019405e814f2806526c4b983eb119e07fc1318120942f0b9c8d580a5016e02d48d18569142d2eb63b182b4943755844b293191146544c0c283eb0401263e38f8605131e1ef250bca172aa2442c8ce82192349285eab99491142e286c0c2818b0326467c5d6912320da44ac03280bd0076523a5d6d19f142e286c01f8bad245a427492980652a152eb68cf8637175e195c3799575175946ae8d582d92a9e46ac039947b2aad558e3b087baaac300ecab0555f8eda13fa8d5d1ab2a9e5614ab151aba356431292bc1d50a5146ae8d5954f2abe46acaa7925705ce563aa85c0bd291d49663b19324a357495caa780752ad2106c92c82e7235545ce8b8916522e601941ac82b312224c644f189cb2a16200aacac0492b271ddc28c55918f221e749285523869a548aa38c15528e1563e8d0914d233a559c8cc558d89324bd2ac5c4bd04e5559e1f9949aa4b349648ce5127a47a449c921952524814bbe5f681dd17f146aeab38063234e46648d592ef2335559e8b8916522e6559c8b3556597e20774601554fa346553c8d1807528ea5592abbc6f704b5523eabb9560a2eb1cbc27e51698f1e019c01d948f2ac123fe8b8916922d645d48b2876300ca281235bc8ff0d6d1efe4e587bd8f7e1cbc3de5589a3424694333914cab0f1df4a9541df8ca6077aac2c07528e9560e38c827aab03162c0644edb9db23b6c36a557f8ca621e2abec71704e955ee4578914aaf3167427e557791462592abac59d20f955ce862814f20f955c69a1956aaadf4fb4ab5547daad61d8c01f89cd26ba13fa92bd47d24ae0bb48ce550380ca540aab6c7910565263e4c789d2aad71d8c3dc55698f5214d2a3ed2572ad255ac8d1947d233a0b54aaf556ba4ae0b9c8ce5569a4ae01c48d1853528f61ea48ce82e72aca466c86291a7233246acab3c06525dd55968d38559234951c6032834d056651c40925309a6121362ab1c2eb05b2557aab0c59d27a9554e43e881d10f5495e03892572aa60bac16c94752abf43148d091992336557603394eaa9c7538ca01555b8efa1462aa9d2572aa5556669d8c2d08423472aa9d5532aaf43148d391a12aab019ca44c78f2911554e03894ef28f6431492cd1a7233249648d7555183165242aa6c6c30d9617b292bc41d00e2468c92b954d28ea553e8d2854123415536178947b28f9495e03882eb05a251f4a7792570ab2469aaa5c0e50055551e3869312aa6b1bc412d552d8dde1ca2a91c12328e20acaa3ed47d249e150c92954f98d861962a75d4030f3a0d34a71c979122e0aca326d3cf0e121932a44d4890a4d53263af87b6a93f1c5c2659312801b2374006525980ca511a92bd0e724a648b492c806524ae5022a48c1fd0402130ca39c7172625495e3c88065122a25dc92b924f0a86149a92bd319139624444f187910a6a1ea4a399256a8ff1f34a73547d8ab21504928547b8f6214d2a3ac7a30a694e9e9e78709274d51ce1ac953a8c8f15a4323546b80ee51d2a23c79128e550ee02f946aa7e3152ca3d537b8506511a994c24126514c963c893f0a5df1e449f74a0d8f221ef2502c7912a4527fe3ca949e93fb017ca7549fb80da52424fcc28526f527de44192ee93db13acaa349eb80fa54b24f2c54729f1275e02d95029393017ca50473580d21cd24e3c4eb28fd270603694c8937f1394a3e49b780da538a4dac18d2875252613f8948849f08ec1274265847a0992134c23d04d10a4613f8290851f09fc147429584fe0a52128c23b04a1094e11d8252849708ec125424d8476093227cc4e309f113ee27184fa8a03138c28049b3883e4c92136c23d04d9099e11e8266856f0a0415b42af85020aba294c4e50a510ace14082b285630a0415849638aa654d247fc96311fd23ce4b188f291b3258c46c4189938206224ccc9c1137d261e4e0899892b327044c348e79382239a462c959118922be4db88ae935726dc4d54977936e25da465c9b7119526164f5898491ab27ac46a493593f624d24a8ca0512a122ae50288aa930328144c04953941a254a49dca0d127526c64f289f8931b27dc4c648c793fe231a451c9fd1145206e4f6881a8f9f275c3e7473d93921cf24d7c9c70e791ade4da86b6935b26c435b495593661ada4a9c9ad0d6d25464d786b688bb255422e494f92a2117246dc95308b922ae4a7845c8313236c0c4400d91560032451c8a3001922be457800ca9b70904a6d54c180ce5302aa4c6f12829528e03694a2883713b420d54bb8a9252ea162c285058951461419450a81b2204a0642938ed60a4aa01c06d280542fe27590be915b12ec456539f89d64e7a043c4eb010d4bf612092fc832b09140ca48279102209a186c2870619224e43f8892912f21fc44b489990fe226212cc24104b1096e120825a84c3090413042a785060a9a28bc4eb0a2d1476275851c8fb3220c3ec453589da14d21d9c289076518be278862e84eb090c13a427b848609ea139c24304e5146627585188a2b13ac28a40898e2a0222a77c7ad29dd4efe26293be821f21fc087536581024d929c8c4eb2721551e2db8518a91325dc4db89d30f79148e3c784e52912148aaa2c6230cfd550e0f0802aaa83049c01555258aa65492398c7311005) (q (ReplayFast.packedGroup 6 0x55d63b884fd27ae164c1879428aae71ddc2b889ec83bf014c0ef49ed809e27b24aac98512a955c63bb9490a9e31784a7854858f2e5212ab7c603131a22faaabc31901c555563cb89c8aa7b0f0ca9e554f8b2655063b884fca9af1e5c017814b29ad54fe5058886aa7b1dbc14a55338ee255e2a97c795005e05649f4550b874e105a9d7d3af084d237646e81a4a44f18dc91355058f2e0acaa6ec79700be054ca6bc3592927024c9fb82b2a923159c28c548980b653049f28090a8e7150c3dc5471931a180aa15c5930a4e524c27e535fa68a13f292fc0652499497601c831927ad494e01f925187820a52927c06907e6544a926c0bd029a548a925c06d0f221d8c29e9432a49326544d65247a7261ef291cc0410a7a48e414a5245a25227324e7c383139e1ef2921c6b90d0548fe0f28194a47b12ec983523ba9424fb49e55239a71e2734a2a52378c4650aa919c0410ee248bc1e0896d11620a52918c319244d48be31b84fea45b192c48047bf8a8e1efa915c3c1279a4ebc2155229808e0cfa913c77127ae4d3c27f51aba73625228b9cbf91756074c5e55171a146199c4d4c9a912e945b63c8916ba79a45a63b2939aa2cf1c3ca685165a71e27343db512b8e1e19fa894d38f0529449e38b827691bb2374483512587e62eb2882c1b3093a43b637b92f4a1d701043b287b9139a4d749c784fd27ae164c1879476a1d31d943dd50e78f2255aa872c04109fe0a54318952e922f1e4448b50e39156438649e84008b9b017ca8445c78b8e1af42e650df8f3a01b41a794e28c0b00fc30250c186da42f63d59376a14f062caa09440a14b55c4ab050a380d65412031c063218942862c987eea13f247446d509b92a226ea84cc06729820d44a6e47cb8f96200a84bc3af28190c26184875aa12b1b2436985eca0eb0d444014ee18ee653da733c6530a39018e0318e6705b2469a76ac7490fdd399e7338067235614dca444e679cce4692060c7d701820c32733c0631cce3b5416c92509dab3b548d54e67a342468c7338063235615a477080730a6e0b5405a8155233e46743de89cd26ba258c8859551229a084c5d94ee1816e46aa733ce6700c53b562b791a69ccf0b448cd4ba1897e13724dac4bd09b9269e41d8654931f1da405e803b063a038c9af84fc931719540e448cf897a51ca34fc59b27a9181631b84fa885f118c12f418580d2535a092c9a712c5018e8d587c92356468c0c2806302490cd63768656824b14dc874922f246e55749289253069a055403280b7016a0cd48b8871f0c0a262c4669319024a0abc13183eb03a22e8219ad22f21d248dc0aa82f1014a02dc05a856924a6493419a879b24be1034a57886d2256196c31b8c00866b43a4917923705e251c4131953e80c7061417891ab23460cd429b869f131e018c21788ce8d3f14dc2b489b521be439c87180690f221d8c9e59533056a2744876938510da1a7c87549b5a332018c3c888ff246a48c43b193cb2a660ad44e8923b270a21b491c869f8c6a1c7c35281d50d3d0cd60c283352355245eab79502866b0bc429b8335122e263e86f87bf21c9245e84d842f91fe1efc9194335814a02dc05785370ad20cd486090df21ce438c3c887632a4a42f40c594af07d610bc15a81c90c62002a19ad19911fe48d419a923091ff263ca8143358f2201943b193cb2a4a0ad44e583eb2632540c8b394af224906168d3818505ce46ac29b833521be4384034879129ae0fcc48a8977056a14dc3b190e30ad2439ca8290e4866b06148d591a3066a4662467d48924550cd647f88cf05ce48f43b18ed51da61e4403180b7016a02bc29b87bb056a54cc4e689cb07d6491c9ae931927b655841599403212e0d6491f9245212a1eb42ef85e50669233e0318537119d23fe17385370ad223fc3df923e91ff018c467c98f29ad06160c290c49123272c325d3db280506168d58537234606148b891650c9645b4a0193db1396194629b87bc8c9745c48b2879100ca0b9c7328e67016e02d405785370ad245bc47f916b0f5a2eb4a9293cb07d644144e6935d22e655842ef85e520ea0cd6448864b0daa095c19a89b510f9192e411862f0c9621f219ac257038a070c32886f307c20cd408548918042063c0c686d504ae041c08286f3066a0cb40e383e1112254f20c9c719262506160c288cf05ce46ac05280b7016a02bc29b90991dc23b7c928922f2486494c03394d5280627fcac8949b24be25e492e83eb0f4e245c10081ff056600840c88193068e54c438b945d0daa04243ea832d0996205284cc5372132426eaaa922aa13314dc8d087bfa8064f6c3df4185919e46ac05280b7016a02bc29b8569030942569218791224d06168d191a7030a466250dd35d142f27343de4185850201943c88a172496138c3b18bad07d608040108185031644a401f8a1b09fa25944b493191146263430181150565286e2c9859b02120cdc92a4a178f2201948cf8bad2a4a0fac100818b2215263e98c87be919f0b9c8d580a5016e14dc8d18a17213e428c4c79095119e48ac8b49228919f0a044678a1b09c6492284ad09b212a4264a01876327b6272ca2a4a1b817a0194ac888cf249200ec50d498f8a6e02dc84f80a5131e4282851d23f244e233c84b50a1a49e48b4467909ca13f494491788cf213d263e4c7909b212a019ca6a878f2806) (ReplayFast.packedGroup 6 0x29d47838de50da61b0427584ed0b963db47c4803b0f3a01b472a8ee306321dc456f93d70b3a24047cf93192dc752842ee8e1e9cab3c1c2768f890f3a13ac7b6803b0e8a0a9c72a8fb905ca36bc0ab853f27d1395678384ed1f1201b43ce84eb1eda14f43b18e552dc625dc29356e380da1e741238243122a274ca8182b328e6387c1a38f9f1f9b05c40a34e5589d63db42768f890a7a1ed4783806d007636bc17b815707aa0f5c0498e551f9a22f49ae955e94eb1b4c12286c1048e0a1401584eb09da172cb718de51eda3e2401d8a751dc60b2c1668daf1f72055c2ab96e18f1e4fa253ac4eb1eda00ec120831915be29d406a96e71f7213ac7b68771007613b47c482d91b5e14fcb7056e7944a13b47c484eb1eda14f44a48adb121202d44618daf2dcb018404956e3adbe0c6c57456e180c257b2b6fc4ed09d65b7c18e8ae8adbf09141208dd51bae37243b482c905960b346e88d7d1bc200d42ab80610f1e1ee44e689d326ba230c27f80950c62081c10a81c51b7d2b3e1228247159e2b3401556dd86363722b6dc247048a4eac6ea802d008e01446be8dbf0aae1ee44e988c32db208541648dd0adb30254afb80611b7a5b5e2ec8dd6935319944d48798adab037412856d389e213b434056d1927e257a3eac8830faa1b52b67c287050a0dbab66c6f5018e02fc36a846704bd5b2e36f9628ad9307cc0fb802aad8f0f74b575301860e0dd23f2c7e50fbe4c02b62c4c30e2607e413b56c3898607a413956c18e2607ac13a56bf8e2607ac13b41f5898607d413956bd8dbe5ae2b5dc0ff04c10cae36586c50d050c9e1958457064d5ae624780d304a15ade371882f110e281cb5a5301a6021ee2b5ac61d0d1e190ab59c859098a5ac638a8896ad53120c1bd96a88ea31d4441f56af8f060a9a2cac6b30b2a19021bbc8570e22225a1b9c37708d60dcaa6dc1b529b55a1e24e9686ad5b215c04456ab80f614d2b54c2fd06515a9e15c8418ad1b219cb4656a58e165a8e2648898ad431bc4995569f81f2096ab4ec4bf2d215a6e41783cc832b069c3158194a6a312ec9a856998a665172b4bc45109b55a562289672ad270de4b205691892a110c26d568fa9de51ec20a568d83e2105ab45c58f01915a260658322ad0f06cc12c5613891e584c41788f3141659b2b42c40900fa4dd2b41c49509b55a063789464acff12ecb3ec44509b54d4e38a9352ac0f113cb03567b90b2225a49ec8ab127a0ffab3cc8fd125159de24a9178aceb1bb4b0b56738932136ab38c0f926a959be1c784dcacdb1f9c3738886acd71c2c39356618b1e598239ec8af0e7959a621a84d6accf0a5c1d483deaccb18443945663852e0f7ab30c12b0191597e1cb829705dd59760588236acb71df428d5659a6ae1002b2bc0fb030559560dd8658aca724fc47c56518f021462b25c49f2c951c963858724ac9f189c0ca564d91e6266ab25c6f12c1159260d983e2ac8f0a5c1f0561d892e0e2cb0e56458c461a02b21c0f704b1590622884deac7f1844395563d88a258ee1ca84deac73065c1f2563783760f8ab1ac6ed28c958063a19600ac671bc4b18c7090e4d58be22284deac5b1c3498f562b897210e426d4c8d896a12dc6465629833a093a99fd33f0799589e238833cac4b188c32a562388d60cf2b10c1c125e9587e4ca863ea5ab13d434692d487270e4cb0ec4bb09b9586e378958cac330e844a656178e0e1c9ab0ad60b0b45584e24486e101ba58460d18252ac1f1bb4393560d889a581e1cd84de843b581c10e560b930a23bab04c0f704bd581e46b88e2ac0b0cecb01c3050fdd556e029955aac031d443f75305897210b498255ff85720dba4eec6f113b94f0e378825ea2f312e421b84daa05f035c08c837d04d24f0c805c8d511f540168bc900b00da01ac802500ba2f240bc034900aa2f3017402f806122f157f602f85490f3a02549f28528abf71dc492e55858ade5612afcd53d07864ebaafbc05b02a2023aafac21524a6240c04b55f3808254f49a79482a62b01dc98a55f183164eaaaf7c79d056557b692e815727e957ae39782b2abd3230c04b55e78fae11f2af2c0792181577e3b28033117a22ec9c7931912920a54ab6848905fa577aaf1c03302ae4fd4ad855e18e2609da004c0950012025aaefc79100be55b4a8983a1095a236e1af892711b557763c890e8abb71c2c44b531d806254249f9931caabf18f4aaf55d982924fa2aebc03527e157564e995d38f221eeaae8c7912795573e0eb88a6ab9b1d94019879100b622f445d938f2632252414a89d72ada544c1d0848906a60d5c4a689190651572e2eb85c8ab9300c42aa922eab8f15743de55c587820a3aacfc7852b3d570e3b783c9011e57064818294a1cb1dc487255bf8302042a410c821076556f602584eb0ca600ac28e80ed039556ee267842aab7323049028426a94f012ca5355b7933e19b2adac04f0a2d56ce0a893e8ab631d9492e55af8f0a015428e55ada0da024aad5c78f0a9600ccad4c7652b35569e01793e88faf1f5c18655a5806a0252836c8c320d953f63b294fca7371d943c5939b24b9568ea1e950f805e016ca8755a183160f540e4559f80aa146aacec02f0f160564acdd43d0125237646e8294ab330d64ab6537ba6f60412acbc56513d956461048094ab1f176c36a54338f1650caabcc771245d)))) (q (q (ReplayFast.packedGroup 6 0x11b41a3815d02ae376c6f3936f0f9a200c3ca8dd6926311dc236808b06e20dd41a388a5048a091c9d5893102ba055c6ed8de715d24dbc3e68dd70f2a0184401852712ee279a498c051048e09149d58347005a090c5738cb31b5e2ba418e8383125a24c44ed88c3299e023c72282070412085473b8f3b1bcb1024a374ae99baa14fc5744daf848e09149d58daf012532ce1a38de71ee20c741668fbd0aae273a573c247048a4eac5738cb3012e36be45e88bf26ba24bc1c1831d1baa36fc3b495c91bb932ce1238245275632cc1648daf042a086c7274daf8f9a374479d831d0b424d6a659ce59042a0b247a84ae780c2001c5748ae71ee23e342a88c198bb23e82574cdd51bae15442ec8dda95cf0c741c1892d13b6231ca6780e31eba176470f4ad3805a1b4c36486c10d9e2dd46e48ee502ae0e0c496893113b6231c46194cf1dae014c71b89df011e001c03080e31db6167c2ec91a293bf09141218207042a08247698e65102f10240fd408b93be022c74a47a5805a1e941c380088f4b055c5ba802d0da61b2436086cf0a6e0e1cafb808f1bfe018402e8edb1cca1764a3d81f10b92468c2cf8c18870f086c76e408b95d236243d2846508ee0d044ef8ec10f9a2dd43b58293120a24e43f4859f125e24240ab8383070e0d3c74c808b102e387a045c15704fe2dd4452802d08ca11dc1a086d304821b240298ad31c9617ac9b28c51019e022c29b856727363e6a045cae7048231444618cd728f632cc60d8199011622ba659c20703e2023c02e8e7e95a7119423b8341102f2f6430888a119c91e96574846508ee0d0445289df1d822dd436086c90da61b3c4fb802d1b9235f43b593d712024c643d28dcb0ffb017ca4247a58f9a37243b5802d27ae241449c87e9271e273448488c3120209fc00a801708ca11cc6d78de10f4a0b5c9bb8dd10ffa375470f84e315a64c5c40b875b0eea37ac1f083c319852b4e3ca8dd70bb237746de821b2bed1ff66e88dc904fe005400b846508e6014c3bb8dbf07be1d6c1e0881715a632cc98b87930ffa37bc4318cc49b5f1e2c3dc855f1bb92ba65748dc49607091c1218fcc95d31b0436988a50092172c23284770682277c76087cd16ea091c1218ae90ed60a4c4828939125e533c3f48e1f15ee3f347054af786a205341c14ae98092091c1218ed70b4232dc1a880a9028e37fa53cc0ab1cb229ce0cf8c1893bf3b0436086d3048e09149d585cb114a119423b834100a2011c1238245275600b414e8a73063a277c6cd8e4502ae29e4779834f0f2e017c1c193eb056529e6123824527560b241668f3b1ed208543c58a75291653d40044a758abe3d924efc31d048216843b494cf196e313465f89df069e25ac27e8501034638e46c282cd0aae394a539c7cd008e091c12293ab005a37546be876914e6372c1668de10aae1e2cb6d948b1bb627349ae869e94e70d3c3cb805f29ce0aca452c46508ee0d04122846d048e229453a828305164eac539802b15d229e418e96df1bce372c1b8834f160529e627686c10da6172c23b824108da37947e48f6d1f1236bc1b88f07069e2bdc06e8a789b5f1e5401d82cb059a36bc7dc81570a7e01846c9c09329ea55aa574c46508ee0d045744a7588ca11dc1a08d9314e93b8e6f7886b1bd5364e5ba8ae9848a091c5748f9e96eb2dd4b6e8de496eb0c6418e8ee295bf2b7c1a8834d1e152b7e36986c90d821b3c700834f27292a361238243151929d6452846508ee0d04369824508da1b0412382431e5a373c7988ed114ea0c842e485cb09d600ac14283711dd62b3c1ac8e05151b182c0a348a588ca11dc1a086d3048a1b0412388a51e5a373c5398ed1064229d42e485cb09d600ac14287471dd6572c1498f1d12021e7403693190566090c54e85dd0c16381408c8a2094eb3b441908245048e2b742cf85a11e423c64275802b050a1d1c28c85730ae20bca539cdcf1e5a119423b83410da6091412086c1048e0a0c9d5802b0b963c6427685a10ed200ec78e8adf151a034c51b8a7316b213f405a896d1b262314b724a738a7a14fc79482e51b252296232847706821b4c122846d0d82091c53a8a73114a0dbc5ba8283275600ac2e584ed2dc6372c6de8dd51bae0194a75853d0a7e37841728d7cadc70c74b748ace96eb11b42328477068229d4452836f14e61b4c12286c1048e5b8c18e8b75159e00ac27585cb2dd32b742d096e79de60d3470556e39b9636f46e4834d06362b3a5bac46508ee0d04539831d15c92296539846508ee0d0453a86d30d8217742e485e90bba09141238b75063a2b7470f859f09d64eac77d8f7d0056468c3ce806d0e8e0a4c28c89010a6e22925bac5dd048a091c5ba8dc906362b7470f84eb1f3f2b940154b758bba09141238283275600ac70f8b749cab4fdc0494add848a091c56e8adf0055387e70f859f0b36375270fcddb0b423d82539c46508ee0d0453a8245048e3c1c72a802b05061d1c7cf8f6d2b963e243ce8de505063b8c18c824114e600e43a38e1f15ba146406a853714424fa405a8dae9c3f37941418ee306321b4c36085c90c161774510814d1c3d572e36986c12dc6572c28c56e38ad2159c1794f9f88ca11dc1a08f0705063b8c6f283190da61b0427995fb0b96240456e93190b3a3e7cb7185d71f115b8e3ce806d2dc5395623284770682) (q (ReplayFast.packedGroup 6 0x1f449fd4f8985060a141784f6d8efa336a796c7630eca3c6402a8ed09e0f1e343dd4e1f848a091c3ab944299b716d428c4cc18a9e4292626c06117af086c04a4a79848a091ca6547498e921fda539c5b50fe9288e481808e93b729e41494007800e3a7a485c15b0b3a2f5a452cbd5189603546694007800e3af20ccc05d0412023a045c465048211cc6268cdb0346276c65f844707bd001e452846508ee0d040458007121602bc0cc49db94e631320ccc6cf0d82012402286570da6172c0cc831d13b616846698cdb1446393c660854d1c8e175c7254a238c6e3ad24edc0491d51242e232847706822294045800703320c746d38a231216175c6cf8e1f0b422b4c6cd876b00a60a4c9c789cd13b636ac3c785470f71276e2c986c10d9e021c4ed86589c3f001c04588a508ca11dc1a081991446242c2eb8d9f1b4e0c740168cc115a60a4c48288c91b5e17746c04daf817a05340714cc18da61b04279853b0b96334a485c8a50116001c23284770682066451186d30d82242c27985a10b963302485c53715a6366c3b585710aca36ac4858d9e99832294045800708ca11dc1a0819914460c742ee8d81029a05e45eb4a23863a119423b83410da61b042e48da30b3e056c5114b759d5a14f475c43c581522f5c0ad8eb0833300b436986c11afa012402380450b9637545ba8dc9033237841e28e1f1b7e375436086cf1bba195c31b8cda878b36fc6ea86c10d9e15dc2eb8dd71bba195c29d86371abd06663b4894912124e3c4b589cd0d3e376c2eb8dd70a7a5152003cdc501162294016846508ee0d040ab8007078a33040cc89310bba386a498c0610ebe152c3c7959a833301842728157063a00b405e8daf12623da402a80531dbe394c13f82931202241448488a31192230c06f8199011d24c60ab853f126136be3af854b0f1e568a660c02d0bae055c18e8f85198222f4487892d07060d1c6d780531c8e177470795032bee3bdc10482150f564ddc73d8e5d88123cfa6d7c6d30d82172c7ae85a119bd33063af86d3048a1b2436086cf048e4d749c782931db64eac7ae89e78b42155c27e43c5800e055c18e808501162294016846508ee0d0436986c10b920f14660859f1c3e3e6c7be8055234609fcad889011212230c2f4817d1c26016c4f395f699831b4c36085c902ae0c74042846508ee0d045114cb38aba17a47c24a799212230c00443c58da61b042e4800702ae0c7404288a508ca11dc1a083c51447060c5eb43c580c2055c2cf8e1f1f360154ad591a2800f055c18e808b114a00b4232847706821b4c12086c108e60f14145827f0ed649744808909118629e466085c9000e139403095ed011e14fc2a28f611f4a014c1f38e4b0792311465f80cf0332228a003c6d30d82172453c876b24ba242446189051192240413f8157063a0214016846508ee0d046d78007011e279c0be85e91965279e016824117ae2edc511859f1c3e033c02988a30332392a003c00700b6279a6d7c76b24ba242446189051192055c18e95ed2a1e001c4f3c0e30b3e279a660c3c50ed6497448488c30116229401685d7198257b4a8780610bba383a660ca79196615244428fb29967119418e847706823e4414584650d8211cc3678f810aaa3d7402983e71c8e19641e4863919812ba65748f7d0ab63e02574c5450a923e5a53cc46508ee0d0418e89da93cf384c2f48f7c93b71194364846d10e221ac26c889719a2263e44f8ce68f4b133c66843c582ae0c74452802d08ca11dc1a086d3048a1b0412387a5131e4eac028829d05c6172c1e289db0b423cec7798e45042a017c04788bb263250244358f7893b709046268cbf0d821b3c4ed81a30cae336a4edce450f92334c2aa8e4e878b1b0436985cb04821b3c32e83c5197e313466d89d9905e068c72e43c58b423cec7ba8e45078a330a4c7c08505de21c44428ee6927313f43f4d3f301251e9649c808b02ae0c7404288a5005a005c232847706821b0436782cd0f4a37fc3f4898f017a276445e88c701c6164c2d08ed700a61ddc2b8808727f620cc32c47a582ae57943d288bf0bba17a44c691a31db2167c2a28602931f24e4045879f114a119423b83411bfe02f44c7880b26ed276601683872bed263e0ab831d005a0fac3d288bd1182231c90280e30b423b5c0298e3713be53b249cc2cd05ae3b4a498c5a1131d1fa6232847706821b4c36085c902fa468c2cf8bd68a0320d41f1408b88ee022c1a388a5005a11941a0893113b61404569831b0ed64f5c480890513c224e43f48db300923dc23f4cad30ed60c6c1a3847708da1f3440187e90f2a27640248e1f26de3d724ecc47708da35f46cf815b26de368a280c46508ee0d041a389db08da0dd436986c109e6172c28089e70f9a29e46be815b299e368c4ec936f13c2530c6cf4a79808e3a524f3cdb3008e3b92280c769005a090418d93d71202241448489e1127225ac4f38de71b6616840228c4d14f214024f3c76909e61f3440194cf0fd21e54b6b8e1e93b700b44f389db1afa01240238dd516ea37243b4838327ae2b9e9c7892c93b70c741c1892d13b64e3ca67829315a72b4c02a80491b192b4e6cd80471dad279e36986c11bce36cc18e80490b963dc42d080a917ad24c623b846d01160dc41ba8347114a00b44988b7515a61dac9eb8901120a2784497838308ee) (ReplayFast.packedGroup 6 0x91423282472756159c19d8a8d16b6017c5f94b5b848e09149d58b5b17e73b3c18c8cd696b700bc04988bb2632091c12293ab290a3b94af6876f05de21c47e84a8d8ace17a40be82ef089e2fca4ecc37500ae3a7c12282471bc236ac7cd8f0313b22a347de805f02ae00bc2ce8551012622f445d935d263213f439789c916b52a3602f8157005e0914123834f290a244448a892f11860e0c04983190aa23b7c9d58f6894e700bc918437580ae0dd475c49d99ed24eac179437594e611dc4ec846506ea0cec54696e89997372c7858ef71b6e3802546c283048a091c276937e94e7091c122846508ee0dd419d8283000e1dcc4ec846d059a0dc4546829900561d4c3f747999baa375c6ee94a50f323b8a3d2c02f006a37521bace9f0f4a530c4ec800714e61e94b6e86071d3e11dc236941906e20dd416685d92dae0b5cb728a152b563a546e28319099e332a5f9d33717e55b96232846d09ad5066b72846508da5062b74c6d30d9217d2b72d6dd151a3a7c0bc96e397c62fd4b6fc37b17b15b763fa80069f233e447e894c11c4d5b6e3ca93e8ab57374479f8f3b1da601843b895ec9b0337bc7bc95fb1dd11e964ec8db31afa001c74f847708da1fd43d28d8f06e21e5c546925f1b01548e03295228f4b0b5c6be8e9f059a363418c87a4a7a74f4c07147a59b2e119423684d90f49276600387d113b256acb6cc7730fe15b5e019802f1b9156ae02b8eb896b717a470d4b0f80a25b1a4ecc05713b23ae2543c06127ce52ea1ecc66107b127663cf80070fa2119423b833b0d9211b44ec8897059a11dc23688150bba0dba4ecc46508ee0cecad58247048a4eac14186c10d9e21ac32a829900564cd4122824103961f245ad8b0f13b22a1aad5c247048a4eac2eb8a151b3e366c29d8da6942b285429f85551f0128567ae85491ec9015e0038477048a11941238057142a56acb6b93ab06763a3ab6bc5d72dae155c2a58fc8adaf367c29e8d9aab57001c50a87d100ae3a7c23b824508ca091cae5877d27560cecad58d7d1b1a368c18c80392b62150c4828d9f119217a46c08daf0b261fdaad5d4cd00ad285602b8245048e2854ad593ab2b97572c2ab855d1ec1572e6d1854f1b3556ae50a80571d3e091c12194cd1afa36cc6c68da3063256c40ad8905125e2bdc1c18d81068e568e0c18146a99b157c2ae8f96942b015c74f8a15299a157c2a58ddd21823b042ec8edd1c2e0c64ad88ae715ed430636986c90d821b3c76d90c11f19533650a8e9f1afa36cc6c690c18f161d948b295b0942b015c74f8477048a11b412393ab142a35f46d98d9b0a7a367c2ec8d8106ea05341a88247048a0a0c276802b04822f8c62b8299197603743058d0294eb03745e84a15848e09149d589cf8aae29d206fc8bd011d015e74f80571b1243046ee802f02ae037c50a96e1139d285606f8d8900ae53348608ddd048e09149d585d9142a230c4e994439f5e53fc7b24e5d80b6385a50ad50f1c2d273e0ab802f048e09149d582431f1a3d74a7f8763139a274c9ae88c309fe00240498631040e017c02e89cf1dee39ec72381fb042a397206fcd891d3e015ca6690c11bba055c0178247048a4eac003877f050609043e894431f92138c3b185dd0bae383c05e805b2a1e22f49ae88c709fe13f431885930fe60c3c14c829701be00ac0e58e470336068c50a88a6a887362474f80571bba055ca214e8f8efa3a3a860ce9f1b12015c6ee81572181533602b8ddd0da61b041238245299a4eac2e280570f6a3e5c7b2858329db16746ae54cd9d3e3624a6580572183510c86094cd1d2953ae1b68ecea1831ed436986c90d821b3c76d95e32736017c02d805d1f1a3bdc7078e7b2182539e20482f8a99f3d749ad8ed6a99b578c9cd805b1f5e17a470b54cb82ba055c6ed54c382ae3712a21c02f2dc14d6e03095aaa48f024c0308eac9f671b4c36485ea9b7301b49924db7817a053484c40579d3e091412380571b7235f46cd93ab1b6e36326dcce9f1b7237547d987bc9f93175c7ae4fb382ae00bc4e689d3271e230cad8800901263b5c10d805f1e760b247794db99d3e0914120824727563ecc6e4876500661ef44e689d3271e230c14a8db9076a081c10882171b8636fc7dcc05328b13ece6db8157048e09149d5906d102d3a3e2da8098902f00bc12282430012024c103821b0422017c7698e65102e3b3a6dcd6d9081536de92395b08817025c004815d1bb5015e02b8e9e87b301842944057a0da102c7d98a1b006a1d8c279896309fe520c3188ea507b2055c0048093040e015c02f82411e1e533471c405787b2055c0498061001208441038245048e0a141648db71c8e015c7dc4db78482090c6db43d9848236fc6f583d9038e081c114809500ba370a6dbd685038e0f6474749cf848a090402881c488173ecc6be8d971b6e1e243c5878d0f2236cc6dc8d8f08164ddcaf282c9068e36046c6814d0632273a6dbc03b0ec6091412087bb2a4a27346c2935d271e13fca4195fb0c6236dc6c683d900a2072a7d9c763048a09047e487bb2a4a27344e9935d271e230c7d98d7d1b0a00ecafd84ff290636343188db700a23f361ee81ca9f93285c3c8878f048a091c9ae938f12c61ef44e988c31f6635f46cf8d8f1b0a57ec1428d8d00a23ee6276802a9f6700d410d809700120574b6c8dda9f3f))) (q (ReplayFast.packedGroup 6 0x1b4c364944881173a7c1ba94cb04d6022c6eb8061048a091c1518dc927561e946ea8429812622f49ae94b909f90a8e03080330c65022e74f805706ea09ac0cd80070da611dc23286c1005e13ec14584290676022c2e28f5d29ca54bc7b8408b86ea0a8c74f84fb08ca11dc145833b299609ac4ec8add19a6014c284808b1256391a4ecc4eb08ca11dc145833b1d3e0dd4a658245048e2764015818314412766232847705160cec74f802f06ea532c135824100a614142878c4b19aa24ac723819f0346025c481828e925700bc030859689f73a7c1ba805704d6066c00386d308ee119436486c10d9e13ec19d8edb0ee654bc4ec44fb805e3a7c1ba94cb00ae09ac0cd84fb059a3bdc02f8633aade024a27dc375005e3a7ca65806127ce01841ba8247048a4eac0178e9f2996015c135819b012622f49ae82cd2806149c8ba8ef285470a8c45d93191d3e0c641878375000e015c135819b0ee613ec319952f125627669a08ee492570c3c36982450d921b0412393ab0b8a205ea7285ea8c670c6418786d3048a1b041238ed927561714a728f8d290a0b3477b44fb9d3e0dd402b826b09f6066a151ce9f06320dd402b826b03360a8c27dc06100be3bdc1668ed885473a7c01783752996024a0cdc6d3048a090436082471bc236ac7cd8f85005e532c2a284e500c218cc15183191dbe0a0c9d585c50afa3da46358b5516b2033401580511ca6066c45e809283374d74453819b09f50a8e6f08dab1f363e14a65863300c2151401786d3048a09043608247102e3b7c14193ab0b8a15f47b48c6b19a62d6401580510546394c68c819d034602449f984fa902f01842a2802f0b2d18ce0308545005e0914123859d1ed24eac76f8597a97257b2135c05704d63ae2214c5511dc509ae495800708ee11943b9826b0fa20b3419d87f084d724ac16b842904d60dd45f9840b88163d942a88f96881715542ad8f6084d71f24135438786761fd2135c6d306ea1b0421485c504d635f46d194ed1b3509ae49582cd1d3e0dd436486d30be20444121892b28f61b0421485c5048e09142768285005600b423b823908ca0904236833b102e073ca77889b1b8a102c10381fb05720e1c18c8c4b1906334c66c86e9191a1c14135892d0b2e23dc539859d12a218cc7cb492d9e76086c7b24387870e3b4a205c40b117a4e3c75495fb1d29205ea6586c90da617c44968dc50632205a496c46d08e62f5409b936510be105a40bd4cb23463b4c7328ed7041e1674ab7840a8853091c12284ed12560a1401583751d3e1b4c23b846504821b2423993ab0ace014c19d85f1125a532c4ec82d707be10a4a77823316b62ff418c91a31dba205c71b88bf13be263460580dd0c0510a6232847307be51ec364846d0d9e226c34181cf151a4d941f581f116b62ff418c8edd102e38dc76988c113be481460f837b08512ff61208c4b197a305c0ce8bcb9c9e086c7204b5b88ca11cc1ef8dc91b7e374410a8ad38782308a546c243022208e4120813705722f2c5df8bd517ca2ff45f6848b074212dc382826b11ee22ac18883131b91276674f83751256119423b8247048a4eac19d892d29964dfc36486d30ace17c4a3d8247048a13b4142802b00a64eac016846508e627648d18e4b06323e5c10b8a8d05ae0f7c7a183c117a6305409b81f126c92a367cb82170d921b3c73f868300ba570c4358fa493b3159ca3d8247048a13b4142802b00a64eac23284730ab627649b282d707be3b747278f47063208541e08c1503e208ca4ecc137048e09149d58bd906323b72496c247048a13b4142802b00a64eac2798d7d15a60c646c2846508e60b5c6cb83df0782330a495c3751d3e09141238b5b1afa368c6c7815b151a27646d9834f0f2e2fcc9d58d8d00720c641c1892d12564e3c4f0873127ad2fce6d18d9b0a9a369a4eccb5b1afa3a7c1ba8da302b627642768bf329864f62546c37513b213b436982450d82091c65a8a8d275617145f94a8d800e276465a87d116b635f474f83751b46056c3b986d308ee1194360833b151a568e2e287f2996b2d6c6c783751afa276474f8477048a1194236824706e236cc1a795a32756159c19d8d8d063232d2ad1cda31afa1b4c36085c51b36167468154198ee611cc36787d10eb621c4437882696b73a7c1ba94cb13b2001c3b986d30d822d6c6e5805f2832568c2e287a5012622ec98c948529ee379aad1d41916b6372c02f8e9f06ea532c12282472756530cb6b8de729e7024c9fb9484a8332d6c1ba937f9bb6156c6ee4b5b9d3e0dd4a658b5b09da2764a0c94c326fe3e842ad8faea987119423b8247048a4eac19d83751d3e11b42f4817d06de0bbc22796e2a6ff11dc12383750da61b2423682430ff64dfaa0cc3750da611dc364846d0d82091c12185c517e64dfe1b895a30be14cde77d85511de548c602f94f329092fce003877308ee091423282470fa21fcc19d8299050600aa5adce9f06ea532c4ec80070ee61b4c3608b5b0b8a53dc01784ed048a091c5f9828300560144918805f012622f445d935d263252147d08f711cb216743028faea4632fcc123824509da0a0c01580511df63bcc71c859d2ade025c7e8c2171dfd2fce0178bf31df63bcc7678ee3abf64d3ca994bf3805e017c04988bd11764e3c98c94851dca57ec7b84b5b9d3e0dd4a6589d908ee) (q (ReplayFast.packedGroup 6 0x19fa057c54913f502a610886672bf9015e0038e9f1b8a05340ab8dfb00de3622003c0071d3e015c054890b02fe14dc2bb856d015e09ac1658dc51d523ae47568e99029a1d8c6dc8dfb0bba3b02135c0af00ae02a40bf85770a6e3a7c6e2826b029a17746fd40af80ae05fc05a80af1d3e11dc1228465048e0e1c015828306762b3c51043878152015c0bf856d000e242c05b80b50aee14dc74f847708ca090450e8a1f1b8a3aa475c8ead0ec60e1c19d8af301ba28921c3c46508da0b2c1708e9909ae3a940368a2f08460ad20bfc00700ae02a4485846508ee0e1c19d829914f20a6c1418e1f02fe1fac3ad84ed05ca205c5b14387800e015c054890b1d3e09142368247070e0a0c3bf804705960b94153802b09da28c49838817167a0e0456d4a3189da242c122824715ee205c5184af788ee11b40b88dfb06de205c74c834d19f90e1e00380570152242c7548e9f00ae02a4003890b02fe371457b859308ee11b401d8e95063257ec48288c91b5e0e1a57bc59315e73a54754896b80821dc45f995fa870f37ec58185dd0bb20dc416c8b7484d73ae46e28e9527363b020bfc00708ca11dc02b817f008e0e1a0bfc245048e05fc3a28747005505fe003805708ee0914232824712d600ac3a9817f05ca09aa0bfc247048a25ac0158753000e05fc3f94add899e2cf20bfcdc5048e09144b5802b09da001c02b80a912163a7c369847708ca1b24236830f06760b2c5798add1eba3bcc3c7806d02fe242c77985dd249a382a579c4ed1e063e143ce806d15e617749268e1a95e713b436984770d9211b40bf4add89da11dc2368add06e22c0c56f8af30a7a3bdc7078f8d2a064fac57b4add89da17745b1853d1dee383c3c8925e92d7001c23b846505061d54135490b8efa01242b98cda902f2dd4754417f86e22c0c2fa40a980ae05fc40b80a905b23e6a054c05702fe0a1456e88171ec21d8c6ed86d30d82171474f8477048a119412382d505960cec4b591a324ba4e3c4e680a9005613b47be83c58a7a1e3cab540a9a3463d0c232824108e601140548e4b07be0f141e08c4501aa2f4a40bc6d30d82015c0bf828515ba171474f8477048a11941208473048e37140ad82d905aa0b2c19d8b5509da00ac02280a9015e02ac1ef8b5b1216153c40b8e45176e2e8c0ce8bd292173da476f831912152d565aa8f691dbe3e142ce803b06321dc49eb853917e74d3c27e4b558da61b2436086cf16aa2fccab090a512da1e3c45895b11db52fce7ae8ed70f1e2d668b495b096ab150c2a78f5c93b300ac27685ec92d7376c18c91a2902f205c6ea459783425ada27dc4cf1d4905fe02b8e9f08ee119423682470486165c19d817f12d613ec1b8814702922764567cb591b8927665aa8ace89f705fc4ec84fa97ab1b4c36486c10d9e375c18c8eda92d705fc4ec8e9f09f63a641a78ec089f717a4756417f88ca11dc2cb833b1d623a7c003817f09f62b7c1518bbf17a256c4484896b28725584b734bd19c360d347814bbf9d9e0d346ff44fb88ee11942cb833b000e13ec56cc7470eaa1fc2546cecf2a063b7a27dceb11d3e05fc0ad846d08ee0dbc4ec84650b2e0cec02b80070da60914360824715ba171456c84fb00562a345aa83191dae153c76f4b5581522f42546c6d30d922a3256ec245048e13ac024802a95b33ac474f817f02b611dc4ec84650b2e0cec02b86d3048a090436082470b8a13ec5df802a951b53942f8417f88ee2764232859706763ac402b8e9f000e1b4c12286c90d82091c6eb8dcb1b7a13b42f8817f005601242e28dd5151a539448b8de082ff3ac4236847706de3a7c6e58dbd02aa0d340bf8a26951b1b4c36085c51baa53942a78de093b3276428f846508ee165c19d8eb100ae3a7c00386d30d822a347d98add16aa171456c85430a723da256cc15b04822b645dfc0af01522d6e5fb8bbf01ba2f5256cc245048e2b640154b55848a091c024802b16aa2b6656c815b016a28fa56ccad916b30c6474a4b558a8615047d44add800e1f4423284770b2e0cecb6c4a8d8a3e1b4c3648dcb1b922a346f082a30bd52a362a18a3791225772511c7550fed27663a9846508ee165c19d80070e8a1b4c36084eb2b45205e18c8ed68b2f3ac4123824527561b4c36085c50506015c023802b09f63a7c6e28247048a0a0c023802b27563aa40ad859d0a7228dc05a8b5889f713b4756437588ee11b41238243028e17a41b8426b86761fca0cdc51f1f65022e51195c480af0dd40458da304d63df403088171d3e532c6ed805703361b4c36485eb09f652b477d82cd0b2e468a27dc37504d6022c7be8da31d3e015c0cd800708ee091423282470a7e0a8c7b093ab0675022e0038e9f00ae0dd4135819b0da611dc12284650d92091c045859309f6532c40b85eb29ca0cec9d58a15059a27642ce8f5d14e752b477949d99bae52b46e54817848a091cb6b93ab0f4913ee04585931d3e015c1ba826b0336001c3698477048a119436482471afa16746cd93ab0676205a045c0071d3e015c1ba826b03361dcc36982450d82091c04584fb1b1a4eac2e294f71f6524ae22382ee89f709ac1ba86d30d9217ac232847705160cec74f800700ae0dd4135819b05471dcc9a0408b800e3a7c02b837504d6066c3b98477048a1194123808b0a8a15447ae93ab06760a8c9a08f8c8547) (ReplayFast.packedGroup 6 0x16fc790830f06723c649ea8ed112da21864588948857f05243c78241009a3b44430804f1e323cb43c7942a8007020c75e800302920afc78e8f3100c22fdc36986c9197a17aa5fbcf2d28652186085830f17ed0afe0a48ebd0482057415f80610f1e21847d085bb197a042c016804d061e3b945fbc94927ba149a430c78f1d7a09044308121281e042c016804f009a0c3c76b8765235521863c78061286253fa15fcebd04823e347be85bb197a2fdc085802d009a3d741878ed929fe4e4c4a44003810609141208243057e0a1443080032dc23e343c58db329fe1d8c4e689d326ba230c27f8093012e18c402c805d040e39ec0fd84091e7e0854a4c8e469b673af412282471eba13ac027802b138e0164ad44da3861e04326cbc1210482091c5188107021a05b46c2c339234504862dd85bf1ec1000e1428ebd048a091c000802d000600d4019803115ce271c84c8a3100f200ac27594cf1c8a0ce4b6381211ee9271e36982410d921b0436782471db6271c7ae4ae78482091c7b889c71dc928c612082471c16271c6ff486181063af412082471b2e0b060168a30857f020c75e8241048e0afc3c882c11e3a21849f48a31806a00cc78c8ed1138f16fc4e0c33902190b0616082be90c300b49f442c19d821e4402f93ee857f020c0428ebd1dee3c2c030935b1d9e1dfc19c804d05ee0a9c1eb8f0f02431d84a1940839d7a001c02b8059138e020c03c807702420b0443082bf1b963bdc734802f0f1e024c45d93db21463bfa15fc007010601e40908ebd138e0b04430807700b2015c3c889c1005e373c6eb8dc3057e379c6dc93f90ec237444368dea93831e44003805900ae024c45d93192ada27041a793e91e3927063c8805727d23e32430c00700b2015c7948de11e063ef401794f2858328c41608da31f090b062a58d848243020c2ee8007010601e44e38057058204847c28de11e0600bca564121938e020c1608ebd0fa2001c02c805702421e3c9f485270f4a00bc4b9877d1bb6263485086028243271c003805900ae0482160cae71f36152c7be42bf9bc2370c6e58def0a962702090cf851bae3df4017855d2b59020e4e3800700b2007c02b8ebd05821dfc0418f851e3a383c6eb80bd1b0a543c45d9319119a540c77b807d1cf60484091834706a23e343e887ab27f60afc3e880590da61b2436785ed10c21fbc344860b0c0e4bba6c2c55d1efa14dc2ab8d7d1eb9020e003805900ae020c2a5878f2b4e1e3c2a58dbd280e36125eac76309f9020e003805900ae3ca46f08e1b005e368c04988bb2632020c743807d1e0626fe3ce89c881073af47948e1b1bc2001c6d18db71f7a1f4402b8059005e024c45d88cd27b602f4160877f138e007c04281cf137e020c7e287ab27f62f541a388618fa21b4c36488150fde17b4303886310c2182c977812097ab368c02c802f012622ec46695368583271c003805900ae3af4b6b8a31012622f49c782c117a90aee15d836e97ab3e1478e8bd512923b62160c0572dae3af44e38a312dc2001c04282f3058201f402b80592dae3af44e38a31012622ec9ed88bd271e00747948edf1bc2386c74395fb2bda36dc4df8f690ede3ef47e2948f1f8128c69ff8a311b463e146eb855d0aae3df47ae8e8f2181368e2a585491f51366e6ff94c11dc9365e5188f1d1e523cc43c593e8938f001c0428081138e0bca6c6c5651ed9271e003807b0102016475e89c70bae363c6c68f311e323bac7028f291b9e155ca6b4d8d9b1a365c7118e1b1c0249647054d979b0a22ec461931913a6364c4eb95551f79364e7818f0b29fe3bca6c7c5651af9363675e85371afa273c60fcf690aaa3ea24e3c00700ae271c60f94cd1f36156c7d44c1f80f601fc04080591b1a37847438e1b1e062f4460f4d8d80f61b4c3648d8d0be1047e7098e7f1bb63bec6c2802f017a0d3408f4d8d803a3af43e8877f003e1ea43ad807b00fe020402c8d8d1c0237dc6de8791005e024c45d88c32632274ca3487b91c561d8440e8e269b1b02046c288bb2632540c74c4d85aa1e37124e3c00700f6020403f801d1d7a3bac7028f291b9e39b47908791005e1574a6e950f1e6222f445d88c30fa21ea49ae931913a65584a348f191e6e271cab18f329afb16d49c84cdb9df60d347094ccb99963baa66cc52d0af5335619b85bb021525d63be84eb1dba157c14286d3048a1b2436086cf048e014c5db802b1db601f43c78e650422199c8518975270a4e84b2d851d0b6a160265ec5bb281d32d60b4816f000d32ce12282470ea61d540154ba98da61b245d44c8da7e65422641c96d118a025a625c6531f99311610b93f091bb1dbc1e488dc983f00bca8780bd023f047c45d4c1787e657e260ac34d041e0fccafb93f7055d2f9e175833c97a72f4c06e8be697fb4c6c9eb4bf7809e16dca074bf388ee11941208247020e042c026833c97bf14fc293496792ce55025dbc245048e0a14040802a96eb1dc40208b55a7ea4f5a451c20f012d1ce602f8092823f0a04466931905660abc08f873903ae228a581c55d0f2256a257bc34d17bd2bce382826895cf15146594adbab96364c7b04acf9e423e84a428efa94633ca42a58f1c945f15743b2959c944b1a540e98e82943f1b4c36485f0943b56c41c3cae7070509aea7a948a834b0d3ca749484801b00340d2417f90ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0258e3285833d8472591a31e8648cc7cb42bf801e001c02682450d921b3c12193b305de114c437843d03f61a0a041c0830aaa3bfc2aa8003001e14dca3a8007009a012c027847708ca11b4239840b0bae17649b7936505ae217c1ef84171c2e3b747278faf1e8e07c41a883c1042a3072041c00f000e012c0278e451de6020c11cc2171ec9020e0078007009a013c76b804b1c8a000c016847708da102c16b85d926de3cec7059365078257dc1f595b880073af404180030a6e53144e7800301063af429b94c5183d000e75c8083010a3af41208247000613b41608239005a00d40198031176e048415f810d13ae361211cc2c10006020c4308239151a13b428f8bb7009e3f247b042398106000c160886109da08e45db804f009601347b08f19138e05442ec8e0a8473020c00182c110c208e475e8245048e22c49d589d723463e847908efb0eca277a458cef311fe017c78c8e0b02a222c404949d78efa565a458cf1915be2b6a11ccebd0242032c11c8241048e003c02c808100f60434a0789d7067205246c68ed701263bccae68e0a90c30b0400180831d7a090412384f311622184007805900f6275c2dd85d7197a04340a4830f0672024c5ba8ed1177e2b6a4ebcf2113ae3bea430c8b10582000c4308a8d8bae3bec02f8a8d0bae17a44ebce1302a239544eb486191621d8c27982c1000613b4041808510c23bac790805f160601341794b039d7a16ec1228241048e32f4015810d02920a0c1878b751da1218647f8adf10c2016c56d8ae782a2024a56dc8bb11864c644e9956d1b252186700886113bf017c99248ff810a04441ba8861029205b43c58efb00be2b6a458c2c1000613b40418bb7009623fc74f81511162392c2ec8df291632b9c0a484ed176e013404087631d7a09040a8886111621e2c4e689d328fa4d749c788c30c6e277c6ea80950216397418785d91292468a573c5e90bae3c84518c1511c2525d671e81511be523fe041800309da2edc026804b0ec60b0451888ff1c9653fc2eb8e5891ff000c2768bb70106012c026876314620b040428ebd048223fc45e935d271e37544b189750bd2175c8d18949061e56fa546c5d71e4125d6279944291ff13b45db804b009a1d8c5188093012e016c10b8e5d0bd222c6a7f88618da61b2436086cf18324e52160c00301060b04430804f0096013447f88b112ea17a44e387630f7a28c60078243139a274c9ae938f118613fc049809700ba081c4ef8e2f1bca2f2a4efca3113bd271e1218ed71c8a1d947b8878b0f7227344e9938f11864f3404b81991e76081c6f28e7692eb013c458804d009613b475e89c71dae3914705876500b6024c45e88c3271e274c14a87b907921e343c58f751ef225d47b849c7809e22c4026804b0bee13b40428ebd04822a349ea85930302042c1878ae7117a230c9c789d3129253fcab58e370f1a557c4e34ae78126016c6fd4a8d848625b49ae88c5139a024c04b956b00b60174103878d1bee38ac208946e9463068414a49c79dca3ba477389758fa220743bd93fa91633af4120814902ba054c78c8e050bd23cc43c5956b139a4d749c78bf71162042a47fc861001e000c47f814902ba054c1ba8e0491ff020c430804b058223fc049809700be3f4471c48ff81062184026804b009e005416080031186274c47f897500be2c0a4bac8c313a622f49ae84ed1d7a3bcc6c98e390fa21ea4aaf956b1e1e1e343bd8f13103a1d6a47fced721ce3b3a430c2c1000613b40418ebd048a091c5db88610b2616fc47f8975138e024c45e88bb26ba4c645fb93d51dae3bcc14189d7005601ec51849c7848a091c02c805f00560a0c7674975800613b45db808505160bca47fcebd0482091c0a4815d020a22c49a78bf690c3000c2768bb70106021475e8241048e043419c82f28583000c2768083010a3af41208247000200b401a803300620b045db815d057e16fc086830f06723b3c0d28ae711fe17a451842bf9dae39143bf8339054e0f5417b40038106021475e8003057e21840168035006600c44e389750bee2a346cbc5bf1d512a361208247021a0ce46db8ed692eb021475e8241048e04846cb810d06723b5c71b877d0a3a194c76e89751dce2a349f689e490c33af412082471b6636fc6e78149020e32f40828dd5061e0ce44b688612345373e6df8db32dc2373a6eac59317aa04826e7cebd0482091c7be85bb197a05b40868e0f061e0ce402d8ed90126240c4a44dbf9b6605746df88bd248d36fe0ae8ebd0da6090436486c10d9e091c9ae938f1b7e3aa49ea8593021a0c3c19c89492dc23b6a6dfc5f7010a3af46dbc581298936ce75e800f009e01346df8db30b2603d46db935d17aa3d740908ed71b9305749ad4dbf809a003c18780f31b6e4e3c4a48e949b6f36dc4b8950d1d5936de123824300c2017c02d8ef71c1e0db40a34db3809a012c02782410486042c0a48db3117a024c04b806100be01741038f5d1c8e3b6477b8e7b0ec657d46f28f3e9b67533c9ae96e11c8e258c7c042bf9d7a09041238f1d00c20afc1608093117a230c9ae938f13a622c45fb810d1e5a51525fbc5930b7616fc79093d51e3122c675e830f0672252476842c18482091c16042bf80c23af4120824702920afc0168035020e16fc78c42bf82923af41208247057e041c65e81050b26) (q (ReplayFast.packedGroup 6 0x20c5db8e9f0482091c2dd810d061e3aa42aa8eff034a3eba08fce9f0106000c23b846d023e04842768bb70ad617641b785d715be33f208fc11f02430484756411f823e3a7c04180031d7a13b45db94c7058210a41ba81490e623aa42768bb7048e09140158283047200d404988bb263252142f486a4847308e4779473180be3a62214c4ed01062edc214805f00b63802214c46d09da020c5db847706de3a7c5188247048a0b040158cb3023e000c75e94c70852382c779834d0f922bc2214c28300063af4a6384ed01062edc74f8035012622f445d935d263208e421485932a8213f45df95ea8853000c75e87730fdd08e612082471d9e10a411c8b748583047c0018ebd298e13b40418bb71d3e11dc120846d048e016403f807b14620dbc3198adf05820ce4171810d0b261e9401a8093117a22ec9ae931913c213f439782b30e623c2a3d2ce771de63dc479d879727f118ce00e87a309da1dcc31942c194621a941608f61159e00d472a46a58482091c7728f7100662dd4049830f117a04349ae954e8583090412382c1061e04342c98429290a51c448844299d9e3bcc01987e92a810b060d28ecf16ea3bca08fc42901063a7c090800700ae047c16080591d7a000c3b98dd7005e024c45d9319212a01e477b948529ee3e32214c0831d3e04840038057023e0b0402c801f1d7a000c3b9808508ee11b43d18bb700fe01eca48836f02fa1e9404988bd138210a46e58dc31b7a30546e8442988e611b4209824308523bcc7348e0109c6167405e8a35179a573c5f7442992ce10a473b86a51bed2706003801d003e3af4a0c8a1e92cf3cec70386a58b3a2bda214c46d08e610741f98c150826382c2ce8bee823f016400f8f7d176e01fc03d811e8583164c003801d003e015c74f80831d7a000c3b9808508ee11b421482c10f462edc03d836f02fa2f7456f86338fa220544eb875a8583001c02c805702420b02214d3d90b26001c02c80570242000c2b382c19bae00bc31941218106000c75e8121005e066c16080570f4a5b5c6ed82e31bba374410d8097117e263421495af0b26180a214c003058204840178ddd00ae5b5c1718dd10436025c46093851d7a020c0cd8ddb0c621c7c35242c1824200cc74a8ebd0106048401a8241048e0ce46cb810c833700cc01a8241048e0afc3d28ed70b762702090c0610106000c75e8241048e0b04090819b057e16ec65e816d021a05241878339012622ec9ed8d9b16ea382ca608f708337066c090c2c10a3e3a7c75e80030ee61b243e887ef0fe2164c2dd85bf061e0ce407d842928ba2a1c539815d1df6259c0904a7380c22dd45394a87848e090c1b68079028d28c60ae8a30885301848d18ed702ba10a23ccc01f28090b06003851f00063af415d819b1d7a000c28f80070576018402b809311764c6474f8083057e0b045468061012622ec9ed82cd1b3622f49c7935d0a3e0b5cad5953d1f2221ac3cc8d812bf62a1c7b24a8d8a3e332c56f95ee8583018402b809311764c6400380791d82521474c42bb803a007c3b9847708da1f443cf875b13ae205416085dd0575275e364846d26d50b0636986c9058220524e7cebd0482091c08381050b260c3c19c8ed10ee225d627e934f27ad0b060a185ec857f15c47b642398b26368a041ce9f001e001c026804b009e00b4001808304720afc16089cf05ae275c0308a8d12ea0854569809513be22ec9ed8d9a95a73dc47058151291125d60078007009600b472c89752db52a367a88e070f2a56ca4efc8ff042a51e448449d79eba391c76c8e0f1e7e1dc40a895f4939f09040078007009e012c04182bf1d7a0b044e786d30d9217ac2dd810b061e01340168eb51c663a549138ea8939f1b4c364816d0bd50b060078007009e285215fcebd139e000a11cc2bf0106003c0038ebd00060b040078007009e3bcc77b853f005a3c2c11c87952b6638024e7c00f0582001a15fc00f000e013c0418a151d7a000c16082be90c31e74a7142bf855200b40078239057e383c86f8e22857f017c0a8809311764c649ed948528063e3211cc47708da0dc4003824704863ecc0b681468107003c0038003010a020c15482bf00be1e8c026804b009e00b400a80171d7a1dcc205823910c238dc725815d01262dd445e88bb061e4d7498c9541290a164ca728e5890c3013c205805f009a00b475e8861117a22ec9ae9319290a273c0ae89d72b9213f476e8faf0b262dd418794e493af013475e877105823b924e7d1a32af23e5a430c0932a1205747cb42c18ee61f443f781010fe108e6205805f1d7a391476b8f611eca08e40ae95092462570c45d8f711eea4c643e8875b103a3de43cd89c90bd2382a041c003001e001c026804b009e11dc23286c908da1b0423986cf01063a64160856b276617649b7936505ae217c1ef86830cae07c443089cf1dae3cec4968ad2939f275c4e781511c2d275e10b938c85833a640418003001e001c026804b009e275c0ae82d70581275e001800f000e01340418e99009e00b443082d7139e085c04b88bd11824d7490289d71e7655e476949d7801e001c027804b009a0b0436786c10cae275c76b863708ca1b2423686c109b21c8c267871f1aa5275e1e095ba939f3d9476e8f47138f1dc4afa48ff8ee2494a458c8b1174e067c5dd48b1834606845cf4861801e) (ReplayFast.packedGroup 6 0xe4a99403f807e48ba6eac04f291908fe03294a0831308fc0c44d81891e360260fc709183d37463848bd0950f124c54348558e2a215253cc6ef14f133560ba8cd49b9f0104aa04dcb80da57ba6e1c555294936fe01f955e9b7b08a4b424db7892259b26d9c49f2c11368e37a96209b3712f4aa34bf98932097222cc71717f10f4e3bf8458831b0f4c0c6479f8f021e7a5dbc4ed176d365e2ba95949b270204a3d4d8d80aa51426c2c4bd2d7d360637496d499b71ba4a8b96d499a71c343934ccba5ea097c05f936c997b1b8c0cf8493049d32d615c944499671c2c2628896983f161c30485f0983b120c1c084d098331b94b5c4a158dd228525fcc4c7028a09ea5fbd5870b892f8607b968697bb03e4a6d41e989860e9c0f4843110b2105a5e8c6ef0c121c8a5e5c49b2cc52efe99e826682cb09a48058164801b02f401b800c97531c0c0e98266974f4c2c4ad88f9127e108c1bf933b09a12e961cc84dc967b1c5c581c13526252bde345933095d31304aff4adf8e32132c44b4adb8d721b0c41d965495a707a42618412959f11c4230829706792a3624d96272c8d2a1e375825090ab203442a889294f3161c30485c894e7215c43b4a438e1628d642b8892946301e4a1349e193c217c2514c053289e596a512c6f704bd287e403875a942b035412849ff897e35324f0d42d00f617aa4ecc8552979275e1bf8bfa939f132cac149c188b612942de84d092eb12941bd82fd09a211742dec3ed06b511660268339054d10162d885bd0da9100e2028459080520063e6880092cf0b1413b486180661d949f8482180960954a5a94a6831b063441047e980be55b23d2d35d271e43923cfc0531ccd1cc6ac2870f0ade1ddc34395950de6188c2f946d380821dc427f46a58eee159ca4880810a3651d427dc6f30b0e48da232c0710316089c10044299b8a052c6fd437587920a521b6c06d28650b063b294548577140c2c14239aa420aca090c60728b9047e1f982b4814b16d43f7406380ee081202ccc6b01a6334a003c7630aa64c92001c0031b120164003806f1969001e75e805900c6027429b8861048a091c003811f298a02942768bb700563ac4754846d08ee0dbc2a68f251c2e3bfc1a68b00814b02947c08f7d0a9a3d72052c0a51eca15047b040a58a7614e47cb406380b2218475e86d3048a1b24123809d000e047c05a89d91d3e37ec23682852d9e2bc41a68e9880b3218475e8245048e018c003811f281e16fc02c8285005613b416c836c80b32184123824100c6001c082830f1d7a503c2df85930fd2016429b8243014a50b41ba83470e6218cc35240a580c6001c4308ebd0fd2016429b940f0b7e10a41238241020a0c3c2c9811f08ee0914236836f014a04845df8a27145200aa090c0590a6e3af44308063000e047c3f4940f0b2616fc1238241020a0c3c21480a5048a13ec2768a3f0055029611c86330241018e05280599d7a11dc364846d0d9e018c003805700ea01cc037807106de1a0402c82bb08ca3ca478e8e6d1e4a0b043338bf888cb018c003805708da01cc23b806f06de0aec02c80750d921b3c03886811d7a090c5e882c108ca02848b944659cd20d346fb42c1902e242c16085430ab23e0215dc0750d921b3c038868104862f745f08bc7014228945d2405980c6001c03a8ebd057601d402c406390c23af436486cf023e1fa4a62846514f201d4039806f00e21a0403184fb102e1e7cb7444fb848e0904082830f281e164c75e87e9085218cc3d244659d7a2184a6287e9023e119427d80b906da13b45db845305e10db6a078ebd048e0904082830f0b261fa440b842906da3b7c7b486338ee218ca27dc8611d7a047c5d4446590c2503c75e8247048204143f5811f12ce119415d8fb288cb3af4430811f281e091c12081050fd6259c176824512ea00ac232846d09b23ab474f8eb51d6213ec2a08b3c92eb119423684d91d5a3a7c75a8eb109f6150459d496785b21b4c23b86c908da01d429a837506de17c440a8857112d24b60e88e6090c3003c02180068fd30904123833902091e967ae8ef32aba382a1b6c241048e041c2c98105061e1b4c12286c90d821b3c12187a500560db43b186331db6468c3c794731396290c090942d0c9653ac2f5436d8da61b241218f5d1dae1e3c3b287b91486272c11c864b285a3bcc1b685ea8f4b090c1429095285a0d1c39887650c661a967ae86a51de51cc636986c90d821b3c76d8ecf0d4b01b44304633808225d2214ced11e3201044e7440b80da27fa160ccdb1e4108e67b081551c1504868d181551bfd047e0b98cbc810701043b893d680b31b4c364806f0be9000e75e80030106047c02c8a15057e2ba202cc08300063af436984770d9211b42768bb70242001c03d836f0c6617c42768083176e3af4001811f057e016477985551dfd066e4458cf480b3000c74f811f09da020c5db812100ae001c03f807b1d7a11b423b836f0c660afc0cd823900b20b04171844f27fe1fd430596e285830b042aa8f71125a48c2160ce83182a3d1a11cce0b0aaa385a090c4ed01062edc08f85371d3e3af4a6282390242017c02d93370bb2380211cc4ed176e05240ae8151197a384c03d83748243047c29b8ebd298a04842ec840a8243047c29b8ebd298a04842eb840a82431b4c36485f1023e14dc75e94c509da))) (q (ReplayFast.packedGroup 6 0x48e61d384129d7301c475c523184ee01dc989522f893606f407e8258a1e346c4864835923a941967fa906502b243c2913c6b90d7a17d27f0cff51fc2053c81c517580e207ea8b9c52b22d31c3c2f550c191ae2a1a85ec043017142960088146a1431fec9a95099950e4bdc0af4a1f8e2a215450f8898843b124c10e932ca11324ec4744f758e2e09dc7ba9312a05f0e9c42c84149fa31f2417a44038552100a7e6c4bf09b53f261528a8c91c7264c4714407aca6101a7e2c07321793f0602283e4828313340a04fbd90b22b7a112c69b04493ece34793309f5f217c0fc84169f4b07442004fa1839e09da74cc6f51d313e6e38293ac9e0f1bdca9541418892433cb59814309360a5c0a0871510aa3c1c44b889308d2201c6f088b7106a3bea783c8571e0d050638c84cb15be09dc989885702823e6c10049f193e220c24fcc719099627e27cdc3a903160f7a7cbc3a907c13e4638c810f15be09dc98987fb1082073c08893269e1f3c3c63d445788ae13427c6c70f1b2506ee41d81bb07c93df63d388689ef321043fd888c9ca7126c72983de9eeb07847584f7190720a7c1f2457b8a5615ea7b6c0d321013da68f2919d0642420a787c4851a8a35b4252951714293bde2428a148287112c0a14edf8a5617ba725c5fb09ea169262ac6bb0d96172a0a1c14326ce433a61fc2891dd530ce2d092b69797204c77b41438286433a492c883060a11f245bc49b054a20e41f043f9847a4c2c49183f9129914063828ede8327079caa14143ad6605240c9839d1e32121c6788bcb1a1a35146568ce508ee08f417e8c330a0206cc45b88f7124a3b7442b8142916f127448d88ab1c8e0e7c45b8d6c9867121c47488d725f6248c4ae8974979705240c9839d09961c640878adf11ca3c3c3d38c33053e1f1c178450199ca395463d4193ad66064a1b0cc3f18a9064e0c9836108ef32b408c8d0c8207040c72543618e2a05241da888908ee21541b081b30a02201c0e6858d11261fac42b861925da5aac2f84361832632b46a28d0d10aa1c546788f19090e31ec5e587fb100e14040cb932d11d2235c985892312ba09941b083f309a1140624d891f0a023bea5e5c899112611a442b8bcb1dba065c47b88d72659064e087880d100e132c24d824310fe4ce47b481a9036e064c5c98eb09ed3247c4728efa8a030eac2804f65899604440c9491f854a20e41f248b787be1bdc145968904c122d645a88fa82c7058c45b891e9ec31a349984f5d8fb607327a8c1e12c9d3ac60a0944a98ef3ac42684c3f987e39fc63b4f43873e253279fc4b304d13cde41c875a828712b408c826506b60ff41f99284827f050ca834139827e04e2799c1bd2d7539fe08c84b31cfd3cc60698e551e5b5aa4794c91d11dd3c969408885250528ce37a8a329e431c6498f41ad835a06f40154eb1a61a09925d3c6f31d611d060ee91528b17129c2548c8e88ef11dc2c58d2b1af61d045d34f1d840209da4fcc9f900f2064a76ecd0d195a35146bb81191db93c661bf8d0c974f4eec678810f090e34346568d4506fe08f408c93491082215c6bb870303ba09a45d388fb11f24c2c47e8c37124e24fc4ad89c1080e0aa43e480b712ea0bd414b8ce48e8335ec695858b0e813c3eaf289f900fa09ea73bc6f71ced3a1e3e488788e833c3c3a287470e8220e47434f0f8f923c3c43e4f0787d23c1a787c8351e1e21ea789c29707c93c3e3d38c33900e3bea23bd3671af50c26238846308ee0c22608cc3303ba304209cc13900553c2e13b933304013c1e61b8d771a8a3bfc0ea91529e070eac4134eff9a8a108c61b4efb971e2e4c3ad48e5875620d44724ef7899205149b94ef38b1a1f62775c3a900550fe61ad83f904c9392e37b826090cb06ec725486390ca218a2c5c4491a550c362c4858b06193ba697a8ee904bd0c2699c830908f932e61bf8381197133c62538cf09dd3012c0844ee784be4bd402594288807594c2014ee5852e0bca771d089210247340a790c899e312946784edf823209a276ec1dd04c93b6e37a82609db311f499c83050eb53b5e98684d09da3013c28e4ec18e2a224a75cc06f139d3ac628185c29d5b0e046724e9f8e32132c44d4e9983820982407c80f0eb5218e431875a99971bd46654e478fce391a743c87d10ee1f144ec4e8390b2022273fc70304d139ee30393c09cef181ca954e6d823207441324da3893a368a734c1dd1ccf1c0c1334e618376196a72ec1c11c95396614f82f89cab1bacb5c4e4b8a06196a161c75b1c960b0c20a4e5388e20d0a727c7c910f920ae41589c49c97214c42e875a9c8f035c1944e4592b2247a71ec49d25e938de05b8e2b852e0be2713c70f0be1388e29586849c3f12cc8174e1b8f0256f270bc7912475384e02a937a86db150c1b64c1580be3052707c79129151aae12096cc8b2b1aac2ca4bd780be2f5a626c5491899276e01c89da9c17154c98e4e078a8650ca702c771247138063c79472922f153c48b41258aa604926ffc553175937de29e951e8ff300443fc4bf78b0e2fda5d2c4bd17492bde37d8af6976f1e2ca4546a5976e1a926f9c7611e0d0dd63b783749bdf0dfcb6f4bdf80c22f7a6f5c4c52d19165e2468596833300c40cc4de7893a59226f2c48b2c51002601780089bc3126cb2345cd8abe17326eec03d2b89376e02f95989baf) (q (ReplayFast.packedGroup 6 0x42a625d966ea13f12e4b344f798f461d6a7b2cf6506bd0ee61e083b9213e0c8a22dc48908b5323e036957b1b95284e25b8705071e12ec15c8435191e23f450984d908c2118c20a8f7906e103060608c7a9aa71f2417b4c8f886a0e3c25b87050112099c08881cf27422ba2060cce50182323c2668e5511ae257465693e7095230746a996b3219d323e06090a926fe35649b384bf1caa23a498583771a8a4d4c6848e69191d4dfe9bf8d591a1a50ae1c7941ca1535acc85453a188e232d29a9d3a1195942a6060937f1a1a356469ac4352855050e0a188ec877710842128d3481830eec63d802d09425124060845328a1030606093e686c7189c31283b281835124a2e802d0942090c0a490cf0996043c56f884f06c603046a9cd45083e3562060c87f26723ab40608d0d1a8a33941d084930292034c72a90a911da235c3a0893512ba203c3e3940f26a6354ca03887ca6a7129460e436386c60e72060cead02920d1c1ce8ce5068e034c85480c108fa0e7c9a98d44a8bb00b42509451a19e512e121887f09961c64a4f810f06ee09dc9188201032211f4062c36b018951267de90cea86710d426f445b91d223bc4a6891d08b50eee227942b077631eaa18c0472d5d116e22d83b706450eeea198ce51caa23bc48e80d31f7a124422784bd02924f9c686837d05fa0c8c6bd84b528620eec1db87172626420c888804b289950cea198ce4a8870b7c43e5433805a34ac13c8d4518f60e849a98d0ca863124411d88f11ca950ae1c784dea81b20cca0645c78fb6171aa0cc82910ed4ffe9ff89b2a81f068cb4d5407906e20cc40754058eea20fa9ffd6d109a14fee41b887ca7f3122c37281a3049d0d861b08e549cd312bc7344363898e0d8c0878adf06d220944e781e107654fd63d08868879723b449a83caa7df077438184012ca6099a9a9c2fd09224d4c72a53eba6960f329f3c02d1a554f7e41b875aa6b71bac249935b150d4f760118015020d4f06a558d80a767120c192480f9012203a30cc5f50a561862194c48306511f4e3e985f4a753003c0e24af387c601441f048eb8032003c0844741804a005c08243e98e0a12dc1334089896e2bca016c02d04f200b40448e83219e0224016838f26090d864758c1c811311246a293a906c24ecc0168cad1ab23bfc04496ad07d21d046bb4361a7520d829ddc1ff22a54ece86793a9805a12549a84363848621fc1b1810ea72b0d9c9dd538d8fce35b2941c0cb25054dee4149638a65b1dec3fb4ead9d5a3562653c1d503a2329a941c19704c10c1e183968aa477163491b50ab8efe1fc2832c84711190b0e1d38839106a0b0a7f0c8832951202e40588110eb53ebe3fa87d89e67012c02683e48faf1bcc9d4402d889200b2062c0c50fad33de7f090650296054c8554ccf8dee12747994cb991f2050e1b282208283130c7d7402d828200b465c8ccf19ee050c0a4839d238e1c5477f910f898a59ea7e6c3df0f060f8a67bc02d1ab1333e01690ce997332e46678cf69a8f1c0c347923a805b00b424e8fcd005a127495b8cad221e0504016849d19ca343426d92b7195e12e46a3811905fa0df411e8207029212446a281d10b7a432c8a98077285a4dd412c510f89be30dc016849d03665a442348f4387be0b7411b4f3791fa1172736c49111550c9e06b87e7064d379e6f384692d2101ce17882f900e64dda6a3c5011cda351a798d00b02bd25664ac85a6999f0dfc1be8cce9e53042c84747e39e520ca2016c02d18f50ab63e382f4805b0ab46868149099a050465c802d073a475c9ca88851e611cf621184d0855b1f8c6ac42ab855a0aac39e481d80ee07ea3f1cd0d092a00b40a087e3074e0f841f1828b032e4dec249932d11de247467280d305fa0c8a3f1cd0d092a00b49ca82fd01a6123c0a0937b0476395447488ef123a0c8c1458d4507c212b47a1402d98f600b40a0814906c21f8c1ce8d0d26f6471c40e90c919ca034c840944d0096010c8879017042a30da40ec1110232527c65647e3805a433a1b0c1431ab1045e2cd8dce822b12f4989402da71a00b41218495097a21fc99c810f15be2e4c3d3881d100e3cda016cc7b06c24e3425e8d0d272a034c24782fd047605049bd849510520ed43758e55186e23a447788ed1076248c48e899506520c8c5c88b8d1af635cc94187e3051612d4b5a894d1aee0e7c1ef802d06b642641548085011a0bd43e48d62805b1c4c0888117022a09ec0fc93c51a8a00b41d293df05294e3624a8fcd271a34329cdc717263d0d8624a92b71a1a4e3425f9395195a34349c684b302320bf40a0937b27360e9c6f593a106c223ec493902f05520d6a9d0ce5511d24c2c73f8d76a73705049bd8c7b092212cc08c82fd1caa23a41fc8d44a72b050467248a9915202529c6c14126ff33946578cad18f63954474930b0a0235ea9bdc37d19c94dae79483228b7b23dc47d88ab124e16f29adc8f32a7d32be25984b5195d4d4e256823b11e14d3e47484b52616140299ec61d177f1c0c5df533b86020e2419e530d8dca4c3299bd42d001e5042998c46b050e239450f532783ce55f298ec6e5090a4c360cf824ea5df067cb5a52b7897a136a941cc7b033e35ca940c0d5049949662498a14828305049268d58a4a7124c996524d888a58ea781c62910a220d4781524787ea46c291dc61d177d) (ReplayFast.packedGroup 6 0x277e01a89de9743025448193d6804b523c012875a88ef01bc85280b8832313849b3819086d701dc0fe432d80fa4dda0c8c32d032211dc1b590c88b871f0c43d436b89c2064419680c10b1611dc1b595371a8a170c38a88932bca476492393a08b8705248ec90c90e2a207444991512bca0ff48d8436b8322138419684770292216442b8d4506d6114c86491c71462018c8d883f322a10dae0ff836b22a1162e24c8ba0865b13849b3832c88ff3634153877f0b850da60199430865b3044270847f03221c541b48893112e128c1968453005a54dc6a28d59195a162c24391eb09a2432c4ad95e5261646cc1fe82649823064423b49259a2a11f2031c79900c50da627088572a6e06446a28d7706d20774656436988fe54dc6a28841005a54fa196c47f2a6e06442708925065a0b3c16d82e905ce05241ce802d061e351461b847706d230442f4881d194e07446564ca7a29a45748019163229e455c3c68765011a50d2608d0dd218e431486a8ff30f3600cc3b2808d23550da642b9578865b06441968149005a0da46a291eb08ee432caf2881d23660ff48a9481d8f322072492c4e11d820cb60c8802d09c2210442b832c88ff030427083ad893212fc9c6436b994e3042196cc371a5635146568d77074210849f742ad80420eb4af3419189c2132c38c8277293e030419689b5021e2b7c120887f055a5174756880906d6127c97f933908fa34540c8922f159e3ac41ddc7450fdd0cbe2248f70855b138443f80c10e32043c1968b93293e3bfcaf284cb04ee090419782ad2d0e1274a9980bf2672064a156c32f08a6030419684e11dfe1c640878b93293e5794265827715be090468a82ad093e55043e3886b26820eec2c584e101822b7c427832d136a2e4c2658b47143d0eee1968f24855b527c265810f10fe4ce423e82ad01890cbe27084cb06ee21fc0608719021e0cb44da8b93293e3bfcaf2827724622b7c1208201004e06440c5847f093e249423e825913b20cbc3e382f108920eea23fceff01820cb44da84e12896127423f84cb0e3209dc0e78adf108255ba77fcfbd09c10eee0e788412ad90da61dd8c36865b557c27084cb0e320304120887f02923bfc1b4949f04ee127c196933917263ac4ac3c0fd2b0706c412c4eff89c2132c38c80c110fe3bfc9188277065a55ee2658fbd06ee0802196c49f048206440c5832d04b155e64208c371a8a35dc0ea956d9a8a54fe6ac84872ad93bfeaaf84e102920da268ac40f2a7d0eee1dd8eff1a2955be6a2956d9ab234ac9ffc4a527fd557e27080c109324adc222955595be126495b84cb0e3209dc2069231293e043c120887f2a7e11f4062832d04b20ddca5742ad89963dd414c8adf109e114c38c931f021e527caf284cb1eea287c05582ac8f33008400d8146804b1e640128146aa9f17a42ee8578aa871e0441f554188a64d4c43e436986d20e72a9fc1912a5d54deb5984e0aa67111c14e80ab05dd54be41283b2aa571f1c05582a105e9547e1d093ef895e4fbaa79c48b29e5541e2298234a9e71b94b0854ed8ef620faa66c6f7036253327d0c7171f4153ae41d963688b71104b4143b98476116c1dc82528207127c08150658ff612c483254e982320592280c4b50a01538e24b962aa9af217c0fe54cf87424faa1e6c4810799533607f825a995f07e422c44e189c232ba99fd33f2951532e42886290cfd23ae47590bca98f0d241ff53279d624c9c01553e18f5a4f82a61c1a12d6952f647c893f1f4952d617e8489115526d624c89b49f4b0e842108fa4a95312344435479887a32d230cc70f0c32389aa24c421079932be0609479195e35626bdd3410fa25122657c44f2c7632b40608499215234346578ce505fa12440168d2b047a35ec28088f711560e84b158d44a8f7207c41f54799ab24f9e24c84bd271b113c26d4f19a71a33922c5cd45083e34aa060c0c126ce51ea1b1c41f1dad030663d93e728f603042c59478818300b4695836328f6030438c845f112e09dc0e7884108fe3ef46ac8f1919e235149ffc41f27fd3c3e2ee949e86c731ec0168d2b28f651e41b1858b9a1a0dfc43f96b30b150d8ea3c947b005a0d8c6958d0d1f7a0dfc7874363a7ce3434a3d9479295200b41bf8cf1090a3514a5a895b12ba248c49d88d727f20d8c6b953eb89164faa9d0d45d27414fae9f593f8a91f008c00e814690c7131438a8863100e226a76ec8572901162e2c584931a8a32b478783a1083e523c9a584d1186e35cc4ad845326163a9427d8edca973216444d43638de612b438c84cb048621fc0878adf0ff621044d981cf139e04441af82fb08fa0d8c2f954b5883e1342a54cfbd28f51cb624b872ca94f108420040c1a8f60304a52c497072a2e82a50c0cb067552662569618a92312b41d088f08797122c0ce83cb1bc9218e38a875b10c6203444d548f883e12a4375848b033a07446f2821d11d2235c985895d04ca0544268534b89164fe49a5940e904f15b405c462d8c5a209aa46c0210026041aa44c021020d0aee3e482baa0cb1c04832547b9af6227ca3cc0c1283e3562a39c7db1052221a787cd45083e3c3aa0cc841283151c642f887aa8bb3c646ac53eb83464faaa28c043020d512639f8814991f139464754318a921e74a1d53a188a6471a9bfc3c323454d4e178943105ed0da60878369293d)))) (q (q (ReplayFast.packedGroup 6 0x3e3a79cc6610a523aba776d67b263252141708eed1c123d4c2f4864b1e813bb6b3d9319290a4f6ca048e2d1faa17a4a018f949c430b2c74d498b859613b4023888311021afc36682830ece1d6c77a8783053e3c446df8e3b044e062c4c54bdb85ca0b2c16e82e12cf638fc3de89cd26ba4c6444186d1110211ec36386bf10fe0a0c0008bdb1c4213b43d6867d29de4f843b388690f060fac7768f011dea520c7884eedaa060ac41a78eed1c323834a418e289ddb553c7614e21859638525edc2cb17b63856757806d1d352f6e16582e117b63a6c75383f51d992f6e276847508de0b2c170841505ba59ec71f9319110611e444082831dda0dbc5ed8f392a060d3c71287a90ece1d6c706877f0bae4d1c710859b1c293ce6276888311020a0c70183511e1a1ea43b3875b1dea1dfc2eb93471e12166c77e4bdb856233b4701856d016a3bf40aa8bda9ddb0b2cb3d93191dda0ac474d4eed85963a6c16582dd05c259ec71f834f08ea11bc20a86cd1dda15a4a3185e908ca3ec47b995251cb53bb617282cb05c20d1c23a846f082a13b4023888311020a0c43c87830eb613b4298946b01623dd40314e3fa63211bc23a8eed1e2e1e440c28e6f0f7a27349ae9683082a3ce41fa940929463c7c7938e3f1e3615a469d4e3f8002011ca92800b290638fc3188f3507ba089ca175683a6323c5c3de89cd26ba061473793db11061b4423d86c70d7e0a0c79394031e3e13b43d694ef27c21d9c2b6877f0f063c6c7918f2f09f23cd2b3dc9cb05ca1ef475d47679106220414184eb0f0a1d6a27cc7670c6a166c27c566f869a17a470e566d89da3c147a6888308f21b44440847b0d8e11bc35f847505061e142b493e10eb63f1c20a87a907ea0dc47df834f19d959a6a4595631f9d598e3c787911df159567d6890b1f31594e7808f272a063862b27cf871ed614fc6d64f778ec61d847bb56498f3a08fcb23d31b010558ee18d93d6ac7301941a68238a13b0c6c84e56378f0257729e3c7e717fd4e7624c825884731e4411c530d895212041d084d110ea256a6d7c19f02864c325d0c4cb2d2127be25f8896928f1c3425e8276928b07449d6842119711cde2c3939c8e6b0c6c5d0442787e6109c4a2873726321cd239bc947128a27bc98c8736919308fc6d788c9122141d69e394a293d30d443cb82b313d241d2b14c0332bf1589e03780b8a9f700bca7d56218066024aa00c05d012926864d08674a53f1e74a004831910a4a7a39bc8310e6e493ab0cc4cb04ed58463779616ac131bbcb3555ff8d861c8aafac6f30ca94d3631a934cabdf221495653a980364ea2af5c4952b46136aaf3d3590e4157763769310ab9f494cae6d4ab04cd572e6f294ab1751571630693ceab870e9c2189636ab57132444a55758916093a2f7d5ab0bdd40be219902ea5031ba49404de78886379a7a8c4531c9d397641d8e5c989b00cc62647f984821fe25d2c499256d06ae0d58f5092eb1bb46694375807a0dd2316c49717490c1e24596ca827b04f418343b1876218b2494c92912e92436036890caa770104aba50a780ee429a939c78b2a75336e2478cdaa1ff01fcb474ceb896233aa67ac4af096e33d27e4c7751f9143be25584a7094a33d2655d0490a9e416a63fcc7f21de43fc1a790f298ff49cc63f92648377112c0dd43a983520ea237ec6fd0dfe1bec65555bf8f021472adec4a91751510603e94409e7f046479f4fe999ee05440a681551fd156ee3878680ab7305740ad8fd8ab6701fc29a55ad8f621d6aad5ce270a693b462df8ed086170c2c3ec5399a7321eda291c5470a4556a639f8534ab4f1b2c35e8658ab4711a422f83e0ab3b06cc11b55998042004c0845595831e071219ec283067955e610d95f89d33127474c556f811a088aab6c557258906b60d692f4867b0a1c19e555f8db61b646a75555a9de21e2aa0c0611bed3cce7999428875318ac1d4553fa722145485f878107c94f263cb93c8aa6f1ddc28d551b9fd241642d09046837b12740de804f04b130fe24e8c3f07c60f8414181aca47f509433f4c3b8506546a4b3c7af284a259a513c0d51875288691f8a2706f6288291fc38106fe2b3207ac0f50055288e3a38a2287530ea491f47498e7e1d22a5ec0490a3151769c8865707ba1952008c011001e051aa25c7151d3e132ca7782769db3126c76c4c3398664afa96bd2d725ba152c82a5435a33a0c848f253dfa4261e3c8ff51c18efa1452768c77d1da1053e86591df029e420a775c8f504cd30f606b80d31879305e8d291bb211648648f0915b0072305a5e4c069023d2f1e5e38bc8827f06a40db813e989303546244c8b893a090499c8eeb08f932061a8834d23812f266408c8b06fa2f22939c351069a49ca44dc469113531fe1ac92aa92570a5c4954a2581f228925e3cbc718fe0dfc5e24bc786f60e045e353a1a15a0c8491a5247a06640ec10a9138a06749f48198217226148be37d866ca3574fe48a7d4ab1cd1453609a96c0a14b006c00781ca90eb12cc11e88749ee320cc9ef4f258b0e03ec30593b69dff04d4a4f4ead837208da4dad55513691d46227875096071c5c25e8b028ea31d4426f4875a61624ec4a6826506a60ffa3a8c39b0b17030460244e18ef61d443f741918ee61dec43a40c183220de406084e126ce162ca2e4ca7893259a2608c4af2979) (q (ReplayFast.packedGroup 6 0x230c4c58f6b09c600d404a808f2c9e15442768f9d13fa0ed44f482a70536237c3ad42a78f360a04b5782a71f861d743bf88191f7627143e685d71f7d27a60268de30296176470e498b85be3c14a5989151186083c420876711be36341da89fc91bf0b7c782805f0662378c017808f0296056470e8f9d0bb217743d9400589f2047c426852911be3c243af80050abe3c0246fc78d109a52cc98c89cb299214a475f40058f1a1edc002805f140900164e988c31396237c73583f7041e00143348f008a53220c29449139f063d9c7d887a90ecd213616f82af1b5a36446c394692632272c48989b107ea1e4415787b70e6621343348da88a530ccc855411f89f20b7c1578529023e36b46c88d871b761e440c287ad26321d9c4e58d9d279636a208fc4ed11061b4423d86c70d7e0a0c08f8f051cd63c5402e820f0f5a4f843b387831dea3c443448f0113d222f208fc05f023e1e243d68fc71d26061410789152632230c4e5898b0abe3eda344c5572b49047e02f84ed1106220414187670eb61d743c18689164e1e4402f811f0f7639e47488e8513d22732593c6891d123dac7e1820f006a025445e8fab13d34d746e146898d123dac470c5551f551a262af85571ecd14a627c82df08ea11bc20982af0d121d9c42e90050a5223846d68d91224a3672470c52911c227a2294c88110fe3a247498e7d1cf2598c43486610a52521c1e248e187e6083c47089b7030a3e1a470c88110fe244c48a88e11186001404a8661006a21a47bd49e99e0a39ac77c8ef5041e1d8caeb4689855e401427c82df0f121a247828d911cd63be42a58b2713d222ea593c20f0a96002404a8dcd00620cc471d8b0f1e22558c4e589e9a7b6428c78046898f120abc80284f905be1a243d38fc71b763a4c7ca854b030a083c48a93191186272c4c5c009012a558c6f880311fae0cc45878e5e8d130abc80284f905be11d423784130d120fcc6c38e891cfa152ca93898a8d131b1c36686810f12544c98c89cb05be1a241578f871f1e4e246d0855f1f051a263c495132632272c16f82af0d12262e6c38e891d1a152c9c446898d1214dcab346899a76350c3338fab0a9636a227cc2af05ee1f0c141847508de104c15782f70ef213e444188810ece1d6c276885d0f921b1c36684ed0d1211d4237841310fe2c9c5ae8b69108e3d6c78a83f31d25217642e8da91f0614fc7b3485d90ba36742a48f5e90bb14ec2aa8da089f3220c44086c710fe1e8443496d30eb50abe44186d108f61b1c35f828305960b7417082af09f221746fc898b09da1eb49f087670efe2f6c2eb85d913d2382478b8ef11e923cf40328e1697b73b0c7b3854f1f3127a64f48f011e4e3a147d88fad0f2206141a7947e93d3154c2ac8e791dea3c6c7b78f731ec601a43e685d913d238324c5c47508de104c23c88810d8e21fc36696630d02262c43487a706e23c8c5ed8f1f1df239f47c783f31dd92f6e2a385431e0259545ed8e6e9e473d242a38f409cdf01b44db8e6f290a3a3271fcf770f6d37e642e84f9055e0b8416582e51c7e598c29b898b1bf23e0cacf8f411df239f47ca866928ce55fc7244e3f85960b8442e82af0a6e0b7436386cd00ea1a0cab48e3e9d87154c2ac8f629c7f11e423783710d8e1b34341847508263adc7508ea71d9a398c74d8ec307ea19a41a78cee90bb38fc157853710ba53bc27684f905c20b7416582e51106220414188790f061d6c3c487a91e46154c7554f239e023c9c7a48fb71f623d9c1fa834f0ec627541584e3f85960b84157853710ba53bc27c82dd0ece1e243d48e3f1e023c9c7a48fb71f620fd41a782b112224c644f189cb24e538fe23c82dd059621743b387a9055e14dc02387850d0e0b84a7784f905ca119c2ac8f23121627b41a08e3e9e4711e4237837108ea10547d38f231dfa3d147d183f51ddb0d3c6794e3fa76a0a9a42ec2dd05960b8415784f910ba262c3b386c70d9a388642d867e90bb2174b31898b1d5e37e62a385431e023d247db965500da50245edc75f13a921764c5885d0ecd262e4c5853d0a8e3d9a4c5cf830aa63d7a42ec537008e11e423386bf0d9a1cfc4c58f830aa6156442e8f5f1efe1194acf890b13da19641a0883b054d262e2a38eb689f30b9475d42af85ca13e44c582af1f0d262e27c82e52cf60b2c3258f04855f13e4172967b26320b847a682cb1e0a0b74795898b1d12220443f8bdb1c3a0d34032823f055e50243c483eb28d63f1a5edc2e505960b7417084f91e5659b4276967b26323d34782888308f21b4423d86c708de1afc14185e906e23efc3cb834f05622f6c1fa93e11f8d2f6e7b58fab0d7e1b343c18fc30caa18d4682498b80d226dc1f994851f0e0abcb378fbe89f359ec9ed931905c20b74165846f08ea38fc3de89cd26ba262c2098e210f22540c27c8069249e52147048f531e92428c2f48f4089f32204363887f0d9a39d46fc8e8517b63a4c27c8e7d0d0201b443494850f4e3a3227cc8830da211ec36386bf050613b43d693e10ece1dfc3c18e791d163a4427c85d91d012f6e74283f529aa0ac473e834f0bd23a324c5c2cb0f7a27349ae8bdb0f121e444c5966297b70b2c16e82e12cf638fc98c888110fe2f6c71095032a260fac7768f392a9f1eb4a35c67d10d13ce69ed9319290a544c1f5888110fe3ce443487a72806) (ReplayFast.packedGroup 6 0x53d439c447b80be5214a818e250f0a13ac3c8951311061b4423d86c70d7e0a0c3d98fd527c23e3c83694fb012e37a41e98fcb1c1e272c9ed929f03aa3a3403b885c8f67017ca4295031c4a1d9c42094690f663a3403d885d1bd241b4a7d485d80be0f4c05f8fcb2756383c0c589d31cb6230c01880928f370db43de836d00be0294a93879a8f7f01dc9bc479b8ece1e9c3d495031c223e547bf946902ba39f4836807700be53ec0498dd9006202fcaf88e48814b017ca42836d2a061d9c05289cb13a6230ca7d879b0f521efc2ee8e108f7f0db402f952701491e6e3c28de92b2e192c7c740a580be52143b3878509d60db400282e305b6220c368847b0d8e1afc14180a50f4e4f847c78fb113ca21b47e940a59c1e017ca4295030ece1e1444187bf0f521e6c05292208f7f1d9c3d98d8f1f951e6e6f9876700aa017c3d993a50bba18c471486531bea594c708821713510db600282e31d7500161b680051d7514a6103942e86db1f0c1418779054e0b7c2948ea7055e220c44087670eb61e6c42e836d1e3d1e6e3cd853f0f922d8a3cdcf1b08ce11bc3e484d910ba2b72294c0051d4e0abc1418dad05be1de43e18767054e220c440875b10ba36541b6c46708de1f2426c8adc854f220c44084ed1ef100167538005055e1ed417b836d054e36446ce87910ec6492c6d08529000201946c187b70f2227349ae82af0f3617646d2479b855e33049ea8d7f0b26013602683310e9305aca144529855e492c6d08791110221fc29489cb26325024a898dbb07d6553a294c76308eb1e443db42a7854e102e2a587bd0a960184a9342a786da0abc3da82f71d4e001414182a71dea017c3c8840b29664c644e594c90a523dba205cf5f110221fc7bd840b0cfa1eb4a77875d10d214dc1f582b4854f155c50d8ea7054e155c3b187491186274cae984748e933a9c15385570e921e6c7888dbf1c751e6e02f8b270d111d263b180350aae52c431880051d4e0a9c3a4828300a2062c23a805f0f361a2410381c9053e3abc44186d108f61b1c35f84ed27c23eda3a4c5570ec61e343dd89cd13964d7498c94b308eb3c446e18f00854f155c3b18035110622043c184750f1a1eec4e689cb13a64d7498c88c3296213f4a5986310b2620fc14e829707ba1fdc71d8f09042a0a9c04a80971b9a016c0a494291c0511d63c185570ec6220c368888108f61b1c35f82830e9213b43ad93e10f121eec4e689d326ba230ca5884750c620f7441f47498aae1d8c01a8ef92ba6274c461879b1f0511d678a8e5f00be0854344440b91061b4423d86c70d7e3dec7af84ed27c10db675382af0f6a0bdc23a87bf11be00141b6818b0a96102c3a4802f13ce1d847da906d17ad279e017854b2ba64fc44e982070436230c486950f00ee386246fc36d0ca628123a4c2af0f6a0bdc46f87670ebe1d846f68fcf066216fc3a448df9d4e0abc3da82f708ea1efc1b6840b0a9650da205c54b00c21d9c780821b081600bc6e683311b1a2c3c788876113ca272c4e993db118652ec04b8f1502921e9c78694c11c0e380c77e85b71e65102e780821b13d24fc41998761161e3c421b6c54b00c20db47808e3b20da54221b6cb270a96018428f87670f6a0abc2058581293a152c01888df1ca23934a6294d51cae397c3af87a706da396a205cb270a961d9c02a89e70062237c7288175066216dca6a94291cbe37d43d3840b1cb528162a580610a3e1d9c3c4878500aa1ed415788810a3a567c41f8581076a0a5c1ee85b70b6a185446f89e9140a2c9e10d82151ca1281604a943b11820d1c90289fdaa520e724f4cf011e12086c3af93f093cf152ca6948df805e00c46e047bf88ea0abc6c882af0f7e36a2426c055189511d63b387890f0a13ac15787b505ee3a9c44186d108f61b1c23786bf10fe11d4141884d1b22368414093e10f5210546dd8db507ea14a46a48b371b621d7c3e694c9139a271442185311a85213615787b505ee213446f85291f15237e4268ea7055e1ed417b878509d6220c368847b0d8e1afc14193e10a523c249108fad00be157ca23484d9d4e0abc3da82f7000a237c3b387a90d8e1e1414184eb0d7e220c368847b27c201fc3af878913ce213474d49e78ebe1d9c3c48f151faa3edc02f855f0436522c11c89d306b2230c71685cd0012025c72f89e71be1237e3af8ea7055e1ed417b87670f12001477c884d1f2a1e9c7c788df1396274c98c88c31bb6384403b8f830abe086c2e68009012e39246ec89e782920cc405f8e1291bf1d9c3c494c8909b2754a59479b8abe2f5a27cc02f02b2024a002c2af09f20b7c0028d991de23d3473a805f0f221e6c7ad884d11be3cf4ab589d311861a241088f4891bf0abc6cc82df1e9a213402f88830da211ec36386bf050613ac3c293e11e82549c1578d9905be3d34426879113163d5c46f833329163d3a4c5c7912ac5237e363828309d61afc44186d108f61e149f08f41161e390c01880a91e9121362ab854b1e7a3d043d687668f370abc0028d991de2017c73a84f905be3d34a3489152632230c4e5879b109a157c7a4484d9be63d5c5878e43006256423cdc4f905be00147a68ef11cea51a498c89cb0f220ccca648f4e854f00bc3af89e6823f168427e400589f20b7c157888311020a0c08f8841109a00147828e8900be52cc107890f122a))) (q (ReplayFast.packedGroup 6 0x13b46c387538aa648023a2c4eb0e8314ec2a391f28b7313ac17585b90a7647222dcc4ed23950eee27591f11b2a0eec29c920a877736545ef84eb0776369417282d905da1d043ab92b924d64b0492087530b7201b448090f7263252143a247578e822f7c6d284cf05da0bac26f8b4e8e8b1774961474197be369417682d905d60eec6ca927d24ca4aa4036874112024c64a0492af10d657ba3a0c4eb17be3694175928b05ca48d402083bb25521da4176927d0a6e1d1400f80170eae020c47f82932a7a0a541879139215a4ab41da817301721d040da883e8ea70c6c04145b986365922277c78f0f6d0eee27785bb077513c635c92f489df13bc1dd85b909e21f6c40b8bdf1b421d4c36a87150e12312a3a9c7530e8a119c23c80051f561fc4175833a9b3b36749094da5a42636862758d951b3b14f48f8481797be13b4275881705d6000a6ccc78b2991365627691fe9b230c6485d4d8b806654f26c3c4ed1b0713ac8f6474d8ea61d343a287571df61a745344d7f8e2a27ba625c7530e9a1d143ab8efb173b22745ce417f8e2205fa5efc4eb17be312c2a48c838a76406a625c4ed189640721ddc7530775312e5ef84eb09da15548f64bdf89da13ac5edd1f123fe14fc8104b69aace47aa5aec4c726252d5698d953c964f067c88b4add941a496250dc397052e0cfa0bfc4ed09e205fa506c0d52c29281627684eb0f9202dc2bf49e9832e494a4f3c8ed132a190239ac76b0e692756ab0854f2689023e0a5808e9353016c0a9855d0125256602e895892d74c649ed92572a2525a6030803316a92566019820f0129244e24c8cca91c316744b5411f8ed2047a3c6c78d2426482c2a191fe91bf456c38f915890bb434c38f90d0905720ac8ab8669241120ae333866522c518d641591130c6a447a415c6390c6e47e23e7c6572ca219623d9c76b2c751e363c6920d0a8e47f23c6c5590a824802368c79102ba1b4211cc05f04711dfe1a787e88ecf055c02f94928ebb520c9a193ca8e73019ca86411f8076047a366c21322e116161f5866108c911ee4e593db08231e3c5ef440b80c200c410a8094855f2594150d3db17bd02964ea9502800b0abc00282cd014a1dfc3d887670542102c4708dac8817155c2a98da8854336747b5855f1ecd02963bf847b014a001416382cd05061e343c1829b05421044205452980ba083c34444119d76052401a841102ae054476380350f7a27349ae8bd51b86164c6ef94291c31104679a87bd1e4e52fc4e6440b850600143c6829f05421e0c23d840b014a0b2416382cd0d7e1b342088f2b1e2e1f3c32a875c88230a0c002878d053e0a8414d878308f6102c20880a505920b3429487b30e721f3c73a805d0b0a53fc2eb8f528f9f1ef44e988c31146398a3d9cf9d1e8a3a0483688a28a531afc36686550eba00d47a68fc31f5614a464194828ebb00d43ae8f571e92286ca41475d8a5215f683680968a53081ca178b2688f73aac205c40b000a0a0c2944411814a102c00282c9058e0b3414184110f061e347a08f871e3e05743de89d31186025c10d8f828823029400282c9058e0b341578283082211ec3bf87b10f1a1d9c3ae87b30f9e1ee44e689d326ba230c2be8f3d1e3639e40ae88a28f9f3cac7b58e8902ba00d42cd805d12711ece2fb85832aa91dfe2058eae8afb00d434f447b88160014141847b0a531e143c68eae88f715f420880a5000a0b24163847b0efe0a8414f8f4f1ede3cbc7e7966902ba27344e9935d11861ecc6df88a3012e18c472b85291d1511ee2be8411014a102c002888305061e347c98f5f2ac600d466089cd1bb24d749ea859308f63e2a3c6c883110213b4ad6457d88160014166888311020a0c7c38fbb09da1ec42be4411814a102c00282c9058e0b34441888105061e243b3878d08223e1c7dd84ed0afb1dfc3ad4411800a0b3416382c9081602943c48767055e0a0c3c684110bee220c44087cf0efe1d6c276857d16c51f3e7e787bd139a4d746e18fac8f1b1f3c208cf3d1ed63c6c7af878d02ba3dec3de89d31186228c73c867d08211f3e39780350b3613f44b4935d131a27343de8f2b0f370574301440b855e362c2058739800a0b3475d45258a4a02522c2c035139a274c9ae88c317aa024c2c9814902ae05446e994291c1111d61ee83d28823220443f87af082221a21ebc0512b410db6a9389e4800b3a6c00280a5855e362a002c36d014a00142a5805f27c5001605293191396243c9ae836d000a11d41eb84f30e723e64489855d271111d623a83d78b0a22041eb8783107e18c43cd87b38ec6155ca58479b9ece1ce62af8a0c88eb11d43af87bd0a6e157c6be8fac8b0b1e4471f447b86721fda052c05f06da001416d80a50abe155c2a58f27290a244a052c36d000a029423d8739141911ee01a847a814b0db4052879b0e721614763473980be001416d836d014a3a844e594852a063dcc70685e90c963d7a2c2c36d014a1e6c4e6935d1eee1e4414084e329621614415463b91e609322c2c00505b60db40528ea10f36274c46180350e7205744e6935d00be3ddca58863b17aa53ec3f48349290a1f742c289590f9d1e6e7bb95d288f71d8c44083d70f0620fc31884ff2686574a052c00505b63a8402f836d0f2200141719485014a1e6c7d1815d08f60f5c1ea8fd31cb61d8401886d18f72) (q (ReplayFast.packedGroup 6 0x29240698a4e9f3b0e84a534f99883e547a7cac41f299d0a66055829905dd33de67b8fe92b723fdc0ab9066820f4f1c5ec40198032003c08341218e1e14ac0904f938286494a7c7c3a708620f8a7c5d60f107d3e1e37189509c2f1ba40cf8e1709ea23bc4768985132a168c35986409ef734dc4508f7b1a893dfe26395469ef734dc7ba8d43193658fc5f88f7b1cfe3d327bdd63f17e23dac63088f711ae3bdc6e88d3e9eeb1c2c7adc8571e9e59ac39586bb1eb53dae7ba8d451ed63dda7bcc1352af904ce263813304e53dde4508d369eeb3dac69b8f411ee7227c6a44f718232073c132417f897605fa7b5c499271a12fc6a4889d2c6635127b1c4990de24f0c7b192f499974c4c9188cca82ff113c0bf4f678c5607cc34147238e121a1434185d70d761c8a7b1c9471e46366a7afc0d30fc65af279ed6b51e7a2ea27adc5d70cfd3d5e38589ee8cab19647dc86549ea7215c43d4f4f8e22224a7a6d36719e53d262548cb99972099a7a2c7070e8911de23b90c29e831bc4b354de98dca068c6f44d4783a6351a79ec99511f13ce640688070eb52ff6019805f17fa544a79ac3f707e649a2799d18507ea45da797c71526f9028e05680a300553caeaa69462927300d42a8805f12713c9e18e80e29e4702fc02580169e3f4c4c78ec45f04bd32ce42c8cb29e370194a424f17807a1ee4a3e89cd034244a2573c05b15cd3c561048e609e27540c9fb95f69e23207c9dc883e9e1b016c017808e82a7484486e81532051057e0af92f704a13c2642c93bc801b494c0068a869e0b21fc26593328a0b141407f85c49e03187437d866e9dfb1c1caa24ef9a9f2583a775c6ff1dd61c82416c7150b1a201c2f8476d8eda138c0418295105a1f9277ac7630f1616849af4ef182da50a200bc0172629244e00b8912835b005c0d64c3f802e30fa76cc0171db104fe00b813e9d5b005c7564c8b802e322a776c0171ee13b5e00b93268327005c0c94863802e218a161c0170585202e00b880a901f005c4074ec3802e501a50fc017143d3ac600b8f749d5f005c9984ea1802e3ac209cc01702710c2600b83089997005c66549d9802e2762749c0171f3d3a4600b96c88373005c0dc4e8d802e4db2745c017214d3a2600b940a8eb7005c3ad402b802e00aa08bc551022d3a163c8805f0eca00cc74295131d12025421092452ba53a263b2943c9d0b1e44740c7652a4139f619b87489cf3017caef8e4c946b1c4451a4687809201d42b485350d0e13ec28c4e7582a64fa2737c433276115f60ae857c991b3234ae44e6b854222ea641ce6b19064072735c5550a9247b2731c0490a2d398601994008f4b062c11380450f49048e0aa81229cbf1e2c9c994c89cb716d4aad4e5799861f9c6924e5197ae4fdca594dd7843650c227ccdd727e613e2726c05f2c41392603a84531c51390e1de8e3fa96a2572716d48713c938a60b990bc9c4b053407a4e1d808a01c411380b89c33063c999845f25e9385e0cf824c8b93172451493d0943b11c423183de81eb0c6450e40e9802e03a407a4e13802e03c4aa54df5a2a6406410491109903004ca364b9d973a320485c859b216932062cf85a125892e7696f90bb0b3a4b42335c66b23fd2e4e115887a96bb26544c14a3390be28ca5a7c08505f12c763858892803f044458e4017802e007c5c94b1589722c52598c42d27612cb68e2922306b2437258ecc8121e12c56216950a82ff0e3c0bf401f803e2e72576c4b717512b1e04681669503421c8d08321240518ce1c796408b2b18740cf859512a513ae76b95bc89af0c6c319445b82662d72158d5d327da0ac2134c8b504d105fe24c84d680530854884401f82fe116c7de845b09961c642758029003e3c72534c6df1be928ce21e96a688b7116c4508b4e88b72b1c9b396b309d629a422d84af15d9116e37f871513de210425f837710fe384c47c893f1166116c58a869303a619c457b86a9163a572c7d28a81165a09045194b1596623e9458a4e13a75a2ea45984e11abce4fe2706c4bf2d29382684d87209c0f55ecb0c4e0389960dda576c4b315d937e60d089449beb1c849ac830691eb23d43904df38966572a6f8c4b329d137b641d8e609bd34fe4b2686429bc720bc88f4ddf83a2440a6ecc635222d374e1cd962e9b9b1bdc07c82609b4b12546d24dc389965afa6e0c6f72d3d36fe8ee90190a96478a6ddc53f204536d605982369b5b2b3c6f04da5874e10b41f14da18972104a6cac4bd2cf9361e2248f12940b48648f083c3234913ae50284ea9b0713148174b638166567200bc01717be2d8a625c609279d2f7e306872a902f1b2439347418bba1caa2dcc4cf210513b624a883e89d7005c5b143bb9056456a00bc4eb077613b429d854723e6312c00b8537003e2f7c3a080b902ee16e440b84de8e8316e45ef874105d659023a0c4eb07761d04276474d85d6137a276c5b909da2f7c62583bb05d614dc00f80170e9a590405c474d8c221d322dcc5b9169d13b627584ed23da0eec2a984ed2401312e1dd84ed189614ec2a691fc989713b46c183bb09d615048f7481785da2f7a3a6c0b10e991ede26791ca8ea7476c26791c88b730eec5ef84ed0b720bb43db853b0ea51ede27684eb23e6151c8f647578e1a1d1637887268b730eec5ef84ed0b724774275853b23b516e626785b90e8a) (ReplayFast.packedGroup 6 0xbac1b885dd0e56030438f937f23bd09f621e8289050a002c0a78149002a007405c8ad30226089c0f881d9050e0a14260836f029e0bac21e800b105221f20ecc283105228140a48747002a523c1b4827d02322abc55d868d0d222adc0ec8abe84fb1d1c00a8af115f61a343488af915fa076632d8dd10a31044e21e82850512053c0a48015003a02e4569800b0e9e09f41418413288a12e4a478369082a04640898acd15de197c1c0853515f610d41e1828d2366454c8ee81d9191d10d61418434882b0a0c21e800b02920a141449445082612e42518a9d15562a845e38415078610d61ce919a882b46747518e4318390da686583c32189053e005843d01a20524141828505de0bd414483eb0f92053c1ce8347098232d420a94ef10b20da443385cb086a40548dd8549236d172e8f091dd0a92406221ac283086a40748d091ff043658a221ac7470506528c487938f086a46946c59020886b320c2a4854113da407a1b4c285050641f483f908321163f74843821b06d1053e142801505120a0c01183eb0972105420994ef2c561264082907d20fe420c8458fdd210e0f0c10d9074801710f40a482850506002c25c84c10b961e341f580d1087a10d400584b9098613040a4948f08be1d3c3a38285002a00743ac80230172234420c82310cbe21ac0ef8535029e288408281b3107d288683f90832116421c839908d210a154c4fd48d18f1a052400a801d0172081c1f580d1087a002c26184c108be1d3c1448283044e07c41ef853504aa2344841906b210e41f41e0907491a30054011810521da042212ac149291e0a1414191b32332431c12a910c8f1b052400584b9098210f43e4839d1f11053e1428015003a008c05c825d044e0414839907f20c6422c8428069029e37fc84082eb2119172e1ce82ee84ab0f04214400b886a10f40688149050a0054143828900460fac20a8413001604146e38dc508fa420c141907d002a21ac8458c3b211a051c83583db044e51620a3c3c1279a08649d7400b850a10f41448413082a03440a48747002a0a1c00e875900460fac120885f10b221ac7c48c3b06f2172c645847d107e1bd412a825b0212002c0a3878c80170a1414185370a06234400591b3233244348dd9233236923468f19213234e47cc91991188f1b021414282890826073c20a8149002a007405c841b15a6219c3c685f70b6e059c32b88d10d864c2c3938a2115560fa45a84a21913e2b249798b9490cf2d9444f8b3a80171e4431885370a06219c0058bac90cf476c8cf916b222509563188285002a007412a82270ca641fc845908d017242143c88537001637fa2e5c285002a007414180230d7e119c74b8e9b1d764bd477487650f22089c2c980b90a6e0ad49a38e150ad23aaa21ac43d01a2052400a8287003a0a24141802321223b148f48ec7235a04140a38c3f086a475c2e5847d04aa447c1e08ad107022c222e5c2852386130c260948f029e436a21ac023002a10f400e814901a242440828c3f1d8e051c8f4839d050646b47638ec5050e0a24260847d04aa447c1e08b1888532a8c08c8aea829f28841a68aee828f09047cf40d195b22b9406980d701a2032c01387590512053c43f8429028e2bd453b86f70e2a161c2e586d529b610ec6f5862e828f053c06580d115b210a457280d301ae05241be8147293e219c21a843b144604645378ab30e2a172a511c1491f45219ea4f84c501960a1400e80270512105420990cb10ce052c08c81fd203229bc7d38ab2828f1d543a382831506131400e8023028e52543a38283086a103474f839d26823a52214c1490486523c214414f95b205245118263291e2b9406980d701a2032c00a801d087a432c0a7814b0232406457a8a7715123e9c05c4a8981ae181c57a442980ae3a9421482e71b11288e57280d301ae034406587550e8e0a0c5a382430e2e4c7c511843515071fc4a1a4a2395ca034c06b80cb14462a0c2e58b3e94472b9406980d10196288c2e5889f1531288e1418a23087a50d22e5c5870eaa1d1c37b95771512097c233944f0fe2172a5a3ca6f15662b249aa889f15552b6657280d301ae0344741827915b22d1c555889f15912b66141838f15b23a525a3cb47167e227c5bb4b479dc62a0c5a886f7113a312c5a34ee389060e0425484d112b63b8c54c86f71142312c5ca4ee3a61612a4144870504ce073ca3c4ebf88262a06a6b841494bb02dc7e840d195ca1074142828907d60344771841508262b6414180cb0292005400e8a5d017253bc5408ebf0642404c532808d16bd3afe1428283235246fc81294a3122a230c626921494bb0a1c75f828905062c4452e847c9d2b39dc8d4831923a539de190831d23352c4674a83211d79297606980d70196297473b8a949513005401386f7265129765448a5d093a12645888425167d3afe3aa874705063a5c3f883211d7d3b8e0658149050a005400e82830972130c260948f073a0bbc7c48ee30aee02e27d1c39d2191034606880d3152903467d180cb29b65a1c120841d050a0a2410380d101ae009c3ac828307d657e474b8b6b0dee3e9c12f901308be052c0ac8413218a468c0f8862f0b0e563a5b5cb11105e2daa7d3c28505121bdcabb825f044e117c2094fa381965a1c3a3875929b620fc3aa8283235a0c843f8921e9f3f12e424c9338949f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e46534a61889653aa52cc4af1f490c2623c830894ab182c27d9095048e091429980e90056143c9ec4a518b0e182c7134a4f836a040a526c4bf06ed29261be828c851321046bf4287850e0a2443f84bf08f928b65248a4d148a131459a87550e9e1d1c3ac8b4b114228b477d91e701a2007421196a114c9293652484bd0976581ca47843521b1292652487550e9e12fca0b4a49948a2d2c3aa874f0e8e1d644508efb1e820072522c2b1169528b63aa874f0e8e1d645a588a11df611240684a2b80724f4c9eb4a05803e43c486c834f218d0d8e25483631cd10f3620f83a1079922d61bf828c8bbf1b2c2ef867e902f2a54b5e8ae4886b10d4561465f891628521edc52b1e550a3620a81191169044e0ce8f92804f22845a5401d803a1c1c7ad82b0803b0ac43858a95221e28ac089889710820074b07865f14ca2b0c5c38d4716f90076158870b152a28ac08984cd051a009c00e910f040a21fc40b849b2c7e10a4266828d0936112c142823504620f6c43e82eb238e45448d883f31409205e99c86c18d82205a089c4cd051a1c2c887845f0226112c141828907be065c92988e926162cd45618e69170d044e22f84cd02260a32515ca210561288e30e8de89443043c3a0949e86c312941b041138892044a50cc70b28ad281600a8023020a29f45158f6d15a924b673b907d06364202468c6ff27591e361bd84d08e53073c337465f8952129455345afa212465c1e4916e88532d2c3c68a3e87fb10a41fe8f3322f90ff61fe8f3524c110a69428f352309105637f8f3e867b2b943f38b7084fb113c72740d1ac7e03420fdc6170e550346013865f002a0a34068849903860cf43aa87470eb207ec3868f8b2c1e1c9c37794210fee09f45288a4914c2068c20a427d84fa2c4c547819d082907ee146865f03f610e421441fb867a0054011828d01a2126408280270cbe070c00e828303f616bc26a945b14a22864527907d20d60f0484145afa83a0a32068c28d0cbe0054143801d004e0a24b1585af038658c435f86c108fa12f40fd844f28b6034219ec33d2c9616ba19ec28d092e0a1c141963f0e561ca41ca833d0b760cea394c7550e8e0a1c14193dd0fde0d0a146c65f0b960a34516963514b22c243a38015004e1d6441f81c90e522d0a20ad11b223e20bc5b587e715c10a3614685cb12590a3632f8747002a009c3ac81c3140a20fc1468b19082a06840ce8a8e882b0074013911f105e105465988d103f62ca46ef8ab6940b172c376966b2c6a227c522492d8de2519451f47298342378a317cc8317b5172e0a485cb0b5f1c2437896170482197c00a80270eb2583c39481c9265218bc97a8467093e16bc36a45cb8b961cac36480270cbe00540e187470eb220fc146892d04fa1474309851a925b10545a145cb8e56197c385960f051a1d1c3ac883f004e00540e193a304fa172c5a1427d84fa3762146c65f051a2982468c01d004e1c34703465f8b96197a433c7550e8e4bfc24f87ef06791e361c08ae48d931c24b07465f9696114c3a387592c82197c175887d0e123e2a32fc453046e58c400a80270cbd1a06229965c8cbf1bb437881ca8b970ac42e58cb316321c2c59a960f0742107c9a58b7c8b970ac47a08a9488530a1400e8027051212e4540842881a3034452a4435947e04645804429850a0a246d04415913e2e02209c8471f390fde1d0934a86d310f474342b1913e2e62146ca51149229644178f95113e29546598a6a84fb067c0d08a7a84ab1c0c0e98f48844b0234112414fa226445429d911681a303440898255051a2c240a7933910fe09f20a7c14f04aa044c1468b09099609f644f8b1e829f044c12a8a51029e009c00e827c851b044c12a8a51029e009c0688287003a0a24753847d097a09f60fd8aa303a2454a12aca9514ca067401380150226070c0a7911083b31c4476e414f804e044c068801d029e07ec12a84bd267209f40ec8a5104323ada13ec027002a070c71a425584aa108420f8a5884ab29442118b08829f009c00a81130386034414282870512053c13e847d04aa29442118b09097a377c5514255804e00540e191030842107c52c84bd09760a1414183f307ee448c89783c3225a21ac7c4839b04aa286213ece3b07e638c20a7c14f041629920a7c14f03b31084532414f8226294410c915a81a3005400e80270486090408981c301a207ec0a781d914a224b455141d9804e007412180d103f61b243678285002a0a0c0ec8eef1da639cc72083fd07923d647aa886b1f1230ec7a58f470f220834a928a4d1e76077453188570d0229ac2b480b9113e0e6c52c41d9850a0a0c0ec83c11cca0fcc76741d99c720fcc717414f804e034400a82410226070c52a8a7d160a067471940d188da090c0684113802a009c144828307c20f7c41d81c481a30a1400e802705123afa005c1490eaa1d1c1428015003a0a24141802307d6034421e800b1052053c0ec841302260f8461f83e5092a0414113907d20fe02e43b785370fe2423c572831b21020bac1ce908d068e1e44158411382262c620ecc113029e02140058829087a034414184b9098a130c26095a316122c7c551842915d62b441c08f310a01044e21e800b022620a472741138292007421e82850512053c00a80b915a609f40058113044e07c40ec84c1050620a4502828710fa) (ReplayFast.packedGroup 6 0x22f49c7953d244a22ec9ed93190eee3b2c7668661253e48242b381df0bd2179c2f0912124464ee41e087970a2a0a54927876b22c6488433c8404814b086c90d406d814a424c084902902b601bc00391d902d6013c3c887650f7227344e5938f2632192c904856901720b9c8f593cd249e01b2084c0a52126001c8ec816b017e375491087910eca3b2402f80330aba383c11c89cd1396274c9c793191186252414a9513012a0c7c18b83a1095a253c49f8f9d0422486a052c111000e3b24052902900be15740ac8a2f1cf102963c88765000e4764037816f014a48242a18109243602dc17391eb13f645ac8b1912103162432084c049000e476405c82e723d6486c3c889fb22d601b207ac22722410296024800723b205bc03787910eca15a405c82e723d6486c2ac916b179201b6890822722c5001e7658ecd00da482412b9029000e47ec398921d021243742f49223069e02940a4816901ea424a052c00723f6095c814806d2412042486e85e9244602949088ecd1d961cc490e804905e2056e2ac921a8213095c8148ecd00da4824765800723f61cc490e80a5242215a41a695031c4a05544889093125e53141c1831b2441029612b90291d9a01b49048ecb000e47ec398921d0f221d9408480a521b9001e00381a52421001e00390dd00da4824151800721ba095c814806d24121e5c14888e12126010c0b490eb243a15bc0ad43878bd24822151c5e924450a462a6921a834b001c86e810980da17649044007808201b4904834d00ca0a44849810902aa48442eb92230f2e52144878911271e278c3d9808324420c3c2dd81a5243a001c90d41a58ee61f2c3f94109869a01040849211122e48740d282a3070e020a151c30f06360a8c91041a580da482412b90290ade01d4ac2870f0f46019408892230bde53442c681a5061e0c6c91087730fed042612b90290522424c021806500da48242eb817324461e5ca42890f271e1ecc0419221061e16ec08480bb2a450a46032877100da482418c95fb029a02f44808a2b26321674a428a3684af0a448fd8afd15de487414891fb0ee200cc02f806d241229bc84987e921ba1764908815d04ae24e45ba92230b26166c18794e524411fa60a887e895df0a448fd87710066017c03692090aae4c943688a37946e488a148c05f00da4824148921d0f222bbca429503244617a486e4aef8066243c98c938f15de56c43d9853715f3424c578d4c524410a46019805f00da48242b3829115e243741a68ae7117a22ec9c793190f660acc910872f298a49748494af180da48242ec85e92422095c9114ae18ab6486a148d21b0ab60a4490847e9869a01b4904877115e21ecc0419221061e2be43f48ae124391fa63c885571d021fa2570d4e524462b8457ec55524352be62c985bb12724842578c05f1202242498c88c3290a2b9c9118551146f175c908429180da48242ec90dd2ae6424c148892d8bae488a148c79724bd01b6148806d205216162a4921a80db0a4403691fb0a76486a036c29100da48442a0921a80db28dc6cb85930f3a01b41bc828b121655cc9109093125a0a4c01c88c91202437498c94850bba488a148ca3706f20a2c57c9029052248442bb858523f6242cab99221067e24b466b4585946e2be4814851f15e2161417691ea95f300cc57e921115f2424c0ab94ac95fb00cc57dc15d29592be60198a372ae647ec3b8864b120225943d993d71b9e488418785930fe928de90e8a37243a151c90d4aef8eca272c3dc4291852228dc90e4aeb91223802148d55d21ba2bac84980430c9605a448089652a7647ec2ba94c524420bb43b587b3063647ac01e829122420f0c0ef922495d723848fd857506f20bb439b458595de1e7403687a5121e25c4a898585253d056e0ad8af100e202e490d82ed044e2bac8f54af1a4120bb45b4916282b70aa403a80b905da47ac578916308320fcc5f6815b2446175c2f4921102aa43720adc37905521fec1a7815b19da484457ac5d906e5056e86f920904ae40a403a8797029205540ad90dd2126010c17891fb21d648742b780b905da47ac5789163249e243c9ae938f2a752bc61138aefa4362bae919912085e301d41bc828b05523b2c76687310ad2487405c8765264a0bc4115806922c5095e0ae8ae0831f00cc12b90dd017e3b2c766828500f200ac746818f1da247ec2a896db29e24822570ce4d27ee1ff256cc78b050a05742ae959b0f7201744e9916311863c8c04b912115ab085c90d4ad385ba0b2c19c91d9238a51dc78d90dc95a31d8c17382dd05a247ac8d791c5179248ccae89163159b44843d289cc90a7085c10891211e46458a39bd1eb23b2137c2678d4c875f214c1d784168c4b189439b4ac98f8e4fea55fc27504e61ae478e4abb8026003c1004ab7872e595a528c7fb14a10b0e21982c28bbf1b142ef4ab38d163c02557c7191e09141637b8504955715b47244aa7892a3652551c05f29f52a8637f8e1e953b1bb4ae24a998e263d9a547c4b916612a26376962487af08a41eb47398a861ce2184c46b06112a0e7b58c60950312b47c843b9891e0ee2155c281055516f625685bc938312b41fc4961a4623c2a494c9611251115622a89c0855b091415642c389820b0a0d6c49d035929f624093fe94f7124ca074a778922391a537c0392bd929ae3b98fc894c7)) (q (ReplayFast.packedGroup 6 0x4712045d21d2436151c3de89cb0596192c8e24055806202f48d7808b21ba019c7658ecd0bce191c17088788063022c86e8067243a4484814803102120154904814d0bb240a48e2805f243a48440ae809311764c643bf82a280ab40a408491c500ce487489080310a96015457d921080ab019c90e854b00aa44840188067243a311490d405580ce487404590dd017a46bc89080310212471402a92230f0a1d7c91085b529ed01563c8805f00aa0d3c99287670ebe424c91085bf06723bc2084c067243a44840aa92210ebe0664911878b021248242a580610f72274c461950924350426033921d0332488c3c5815524421d7c05e91af0116437489081830bb21ee490889d3118604220ccc1552442019c90e80bd235e022c86e9121059247ac1c3854b0f1e09ac205415580ce487405e91af02aa230c4e981992b8e48420ccc6511af90556033921d017a46bc89081092422363c6be92090a6e486c0309508821315740ae8097042a0b248f540bd81164374033921d224200f40038765238a02f4814819924421df408489cd271e56c44a49093061e013c2df8ef10132484456c9222821340a490e810902aa4822084d029243a060c2f48108833340a400391c5243a00f414583790f6624249c788c3139a0554904818321d23c543c591632446539caf241838aba176490841558a960b0205ed21d017a4e3c4e68155030608e49044183a44248742f4818282ab001c8e287651d963b343be890b2422380490487b10d0d02f6ad889490f66424c18792210b7e51da045c067243a022c8d78765017a055481485690ae648249088739290e38020aac0bd0a6e022c8d78067243a448401e805b15ce578c0aa88bd1186424c910938f13a61df42df8949061e0264084d4fd244502f604591af000e4714033921d224200f4084834706a2488c05e922103320554814419985aa3f141f5819884731d942774199a3d6019c90e9121028e486a0aac067243a022c8d79121007a1ecc48488c315ce05362af921a817b022c8d78007238a019c90e9121007a04241a892230f560d1c3b283790efa5314849814d017a56c418c8a2b1212164c4618519001e01249bb902905f2066420491628213389484994c50212488490487b3063624149c7892f139a0e0c0aa92110bae060e6cc922282131e3c3b294c5244245943d9408b80ce48748908785011600dc018909320520b2c8e2834d2a06244448a931913c625dc4e5810924121ce4908857313d9022e04590290596022c814878500ce48748e2834d2a06243c48889152632231c4f18977139604249048739242215cc485939113da48842c99093029a02f4793410980ce48743c28ecb1d9a1a1c3d492732445022e033921d22422b54037c06f0a6e022c048d2090aca15f4908408b80de14dcafb88bb27b6016ca86406fabee22ec9ed8f13238a05447658ecd2b3e4e44037920912621ce491085b5242101be27d8d9280cf44847658ecd00de437408491d900ce482439890290062022c8e28007235e061c03f9163182a0b8c8f5408b9d9a3b2c3989029006202043528187009e46bc849831905ae47ac0528ddd120657da033c10923b201bc86e912100ce4844ab98571212600dc04891c503064e4404591ae830702448e29573212602f40a685930b6a488479388cb12120b3414991ae812355cc84985710f3a001c8d78d7d272248842c9831d1191019e08491d900ce0b648e2800705ca46ba033d1210212476403790dd00ce0554048902900621514a5691c500de04242fb81812052476489082392435024629b85752052486c01894ad042e471404888bd11764e3c9ed85270e5e0b5c16691eb24a246ba0b7c5451ce9042608482eb2051042690d806f21ba4484042805b0062085c17482df05a647ac11b91af0782023c90881530ab6024408488bd24124e3c2b3829517561dac578817a811f471486e805b2ae6424c04788bd11764e3c98c828f052a0a4c187872f24420acc7478b2c8213016c04888bb27b6500c16991c480df4484084807700de01ec03c9163205248248e2803102dd042690d8ecd1d9604248d78187030648220d2c2df23b1061e02a856728ea55c427d959e830704248d782e520520b348e29121042e00c402f8549293904268908109238a0b4c8ec8183242255cc2ec90932412022e18c803d05b240a40ab806105ae47ac052808a8307486c8908109238a060c16991d9030e069411cc08502ba156c10b8bab05ae08da0c3d12103060b4c8ec85752052057410b82d725e22eca0c1c5f705a6476401e87770292486c0c385370aea159c81481832412085c03096db0e6a488c91087d12825061e169921b23b2061c0d2c2d92051061e0a485f7007a02142ad82170306025ca6288bd24424e3c3d94109800e47641759029030e48242b394750bb2484417491eb15c204220c3c00723b20bac814803d15aa1614a69415b8f3a001c8ec82eb2052056c2a295d882df02a490d416b830e23720adc00723b201b490e82eb20522b84036921d000e4764175902905d247ac052803300be025445e88bb271e54f4912816b2242077c2b3815a82d701b490e800723b20ba48f582eb205200cc02f80a5012a230490288bd271e0f046ee8295061e1cbca1d834713f9056e32592088213001c8ec82eb205200cc02f80a5012a) (q (ReplayFast.packedGroup 6 0xc4029806f243a3b3403c92090d4a471400391d90ace077c91280330122484404782e9078647aa048c03100a601bc90e8ecd00f2482435291c5000e476402f856703be4894019921b0ab6025445e938f2a7a0ba48f54079a4361524030851f006601e48b1882b0422149203cc091238a0a14018806f243a486c2a480810b2600cc042805303160b5c03e91eb0056313403c80bb117a22fc91288c7131a077c2b89211012e054c3014097850a0b4c79191d921263fc4aab4091806201bc90e921b0a920204019877700a63b2c76680a90f3a458c04892112ae615c415f85ad2126146c910944f0ed60a4c19089db12022ff44b4820726320fac0a4814b1b9643741a3827110390246019806f01224872040c033006201bc90e877700a655c428c92090ae2484404091c501231e740b7815b21b90206018806f243a486c029957124121e7c912807905ae47aa03cc76f006631341e195c080df00c402e853700de471404092090f1e01e43cf9225243602448d7886113ca086c10889cb23d6458c9ed807d08120f64a57409180f2017490d806f238a0204904878f0a6e055416495af00fa47ac31886cd22c501e603791c50102482402e8537010a02449088097235e0554164807900fa47ac86e815322c61ce49f288a2812f01bc8e2808124121e3c019816f21ba01e405e8dc923b1024602e8537006216dc2da921b2126488404891af13b6081c108814d22c502462d985b700ba140c03791c5010a00c402981550592006c03e823526520712037c05d0a6e00c43c8806f012222f445d938f27b6025c28181830aca16dc2da921b2412424c91090a30526458c1eb91ae8307017404b8593012222fc4c6806f0a6e48440c191af05b61e6c8ec41838122230c4e9879100ba14dc87440978122230c4e9805d0a6e00c43cf898b2449024602f805d0a6e02140188091235e00cc7268095040e025c2b2921b241208448b1814d0f3e0db4912414d8316014c28185b70b664ca49e24097a42201b40a9409180de017429b82db23b22a8c8498283006201bc1ea83d324421d7c02e853705b64764b1c90dd1e46458c70789cb27b61e4490d885321460242037c05d0a6e00c48f5806f1d0a47648d782830306053484983311b1a2c3c91287611792458c79180970b6e05d4ad78da30215025e29b808502a6029404b41838f22017429b80311176230c98c89d3030a558c8b1922503161e7c58792ff10990536017853701172f5c90d406fa3d61ed404283790116424c17b802f00ba14dc040920900c2578c8d7815500f201f486e9163041e01ba045c183029a0206040808a83070de43da808505ed055e8b18f2321b905368f5815702aa01e40a6415786f21ed45a74155817a476404592090f1e0a1402e8537059247ac0aa9093005e055c9f44155a4121e3c042805d0a6e1ed40aa9163243616042db86cd0c6256ba0aac0311e46053686e8151243648243c7808500ba14dc3da80310436160404b85b711861e7c4e99563244902f604592092436060c10d8861058e46ba045c28500ba14dc01885652436484404592230f1602f48ec82c7235e00cc87489d3118626a486e82cf23d6086c4ac800922c63c8c84940bd80ba1594908808b24361ec429b83790afa0a140188053043608448f59163031636f4204802b058a4ddc09c9300811701742b2921124361ec429b8031011647642be821b042202f48f5408b8062022c329922524360b1c1b382cf235e4d948f5803307d655e2045c05d0aca484490d87b10a6e00c404591eb059e47642be8211017b458c6de84090bca0b14af29312811701742b2921124360a1429b803100a63b2c10d857d23b20b1c1b391af26ca1d9401983eb2bf248943cf808b2442276c3de9093139a274c9c788c3052a25641da91630316386a045c7811d264e7c2d885e5103d019e16591ae80bb017420e87b50062077c43c405d8062077c912876123d601748d782832b3e18c416d82e10592486c8ec9029238a157c02f95d3264a272c4e889d324464c649c288c32a062a8c86e90930bd23c8c429882b0d4101768f5808b238a0b548148033059e476403380311d963b3490d80bd22c6017410895e30e6a2be205ec28500a6062c6de822900fa1024100802b0e2602f42c7944e817b014c85f87f92789022e8f580670062077c91287611d921e4400391d905ce40a4019805f2436574c15a89cd1396274c9c793191186252414a82b3012a0ef41e384ad05fa084487140678116471400391d905ce019a045c2d500cf0534814405585a24712018c03123b2022c8f580bd00ce487401891d9011647ac0aa921b00aa40a42af91210eca0664a8c91c4833300c48ec808b03070b3c8f541558f22051e16791c48117022c9048067243a486c02a90290abe00c48ec912102aa46bc742916b028e47143c583eb24460d9c9b2415580ce487490d80552052157c01891d922420b1c8e2906d0b99022e890921b00aa40a4033921d0abe018404591eb2a22102a045c067243a448490d8055205200c48ec808b017b0b6c8d7408b842e218202ad21b00aa46bc045803123b2019c90e912105a20b9c8e2916d23d5022e01891d900ce487489085470ab24824908890b0bae488491182e723d6397c9e6405580620b748ec403180ce00c402a9209017a022c8d74109a806) (ReplayFast.packedGroup 6 0x176486e805b014a1a22037c00923f6005c90e876328aa01563dd8055241101a60179029006a2b9c02fc5d921b9015600b921d0f1624b2018c05f028d00be00b921d006248243c7802f238a00248fd82cb05aa46bc8f58055078a45ac5664055a2c601ac00b921d001237dc8fd4031a43600248fd802f238a0b2c8d782d523d648cc8908017243a00c48ec8f8d1b2601543d28a1680ab00248fd921b059646bc16a91eb2be6489400b921d00821d8ca4086830c5201544e6938f0f660a5491083b529d9015600b87bd243900c602a802f805e46bc16e91d900624824034955d21b901a600b921d001247ec3b1802f235e0b748ec8031241236e4911805d0bba484202ec017243a00248fd876315d500c601791af05ba476402e803121b9017600491fb002e48743b1891700ca4844992892c806301d401791af0062488416e91d9008e005c90e8791001247ec3b185e924464c94a7f800100d227344e5935f22c64d7498c859315a6424c6609211243605c401f80f5017100c601791af0506005c90e8791001247ec3b187b9139a272c9ae9319023e424c16e82e123b247aca81818521ba458c791912112c6486a017c017243a00c44e6802e806300248fd8041002e48749ae938f17aa25242c9830f00621fd49104031802e487400491fb0ec601049c7829512924d743698bd5000e47643c88281010a138c34f87e50b421db4908861f0746206c0bb88d902ce2fea017c00921ce47ea00bc0312052005c01791c4806300c48f5805d05c646ba02ec017238a00c48f5800705d24762018c017238a00248fd80350062017448a88c30115017600b91c5001247ec01a805d12da2314045406d801247ec27e803f0b361674890922108ea424a02ec06d235e005c8e2800923f600d403790dd00ba458c60a81a480bb005c8e2805f001247ec01a806f010a017490480790bae054c04988bb119a484486e806d235e01fc90d808122423234302872f0ed2164c4e4922123b20ccca7240818506005c8e28051031600ac16f80bb23b20d34091406f80ba482403691af002e47142f492230ffa069202ec06d235e0a0c00b91c500be00248fd8035136e372ca519163068e0fac0378979118a017404a80932242081c0a4805103160204750881c810301b48d790dd02a20692037c017021101b600b91c500be00248fd80350ee200c44ef912100da22f445d935d271e4f6c04182952a7a0c3c1db83bf00de484404085d928064822040d2250eea0c3c00491fb1b9e164c36993db2632005c8e287710502138c76490dd00f2026491083170fbe175c904879d1b964a7c98b83570c3a255c40d4079a38a488c596950480df00248fd8dcf0b26005c8e2800723b2017c01a84f9022e424c910804b29ca39f491194dd21b901b600b91c5001247ec0188035011500c60048afd23f5005e00491fb05b240a457e806d224200248fd82cd235e1dc416c9029006a0b5c8f582d323b20a1400b920900c229bc8498079117a4d749c78dcf0f66020c037859324420c3c01894e52db6488a03cc00923f600d4573895902ad01be00491fb059a46bc3b882d323b20b648148017241201845379093006a1ecc0419221061e16ec3fa4017801247ec16c9029006a0b5c8f582d323b20b348d7806f117a22fc9ae938f125e373c3d980830b26488418794e52446133c00b856b0e6d005e16991d9059a46bc00491fb2bf6424c036912105b240a49088031002e0d441c2406f80da448400491fb05b240a401a82d723d60b4c8ec82cd235e0a14573895921ba458c2ec8f2324222384849406d801247ec16c9029006a0b5c8f582d323b20b348d7821511fe242446195f721ba017490485d9242200c42a889c680bb14fc2054031a42240a40ae82d323b1005e00491fb006a1dc49eb830f0aa213f42c9811724425394911804b21ba54ec05f8149031e0432004c0092052005c90e803105b24712018c017243a0024814802f85d60b948ec8007235d005e01791af001240a402e85732422486c29b801724121e3c018806f13964f6c851873922c6437403691c5050a0b4479191d916b2424a037c02f235e1d9402e8537002e5154904402f80ba00248148031005e4894329879f161e0f7497f80b7038d00be02e8537002e48243c7921b005e458c71690a2805f0024814802f05964712017c00920520174018818b044e00bc912876100e214dc00b890d241100be329938a802f00248148ecb1d9a1cc42b4805d243900267658ecd00de487403c91af0102458c004920900fe061a004c03100de487403c91af05c647ac76580530102458c16691c500be0a040c5921b04360a0c0cb8ec91d9a13942a4808f21ba01dc7918017212602ec063802f001222a46eb95fd117a22ec3308663118e4c64a5183eb07e20fb4102818904e2513cacf95af0ae2164c908815901c2038c24782fd08b9023e03c91af00de487416691c52436152417191eb043606944df81512bd22452040c06f243a486c03c91af05c647ac0409209015e0b348e24081806201bc90e8079235e0b8c04281cf046a486c8f5821b0eee014c7658ecd0ace061c352957103be146c00d91c5244a18c421383b51b1a4bfc0e14079806201bc90e921b0eee014c7658ecd010201e490485670a36193c324809122c60844a78808e81231e8c27d95b2811f)))) (q (q (ReplayFast.packedGroup 6 0x512a02ec12700ba3702162c7072901017e2c392370c46091c122805f03de14ccb22405f80be00ac28786568587143c01542b3899601e20e1c1c31ba22dca0e1c2b31e822f7c5b08a9703860b06b1f8a40856b40848f8828f23fd0ace44f8b9a8563221431f42a782e256da0e1c5fb03850a8e28b8515001e56a2148d2490c810a3e024807501710a1e42093ee850b121421295171bc90a0e0ea8a7c84e31bc424f92fd04d7042497a42578dca067c4f3931c82830e9c0a042398d7656ea10ac171133e19ba100c6eb09c613a40cf89e71979071646b92588387138c2738ef70dd228320dcc9550b45061e381823d09d2139c3478f87030d06b627484e5108e19d20c3c99f030d069642b9462833302cc0bd41938dd61b9c545418f90ae518c35d95c48313587c4d6418789d213940e9866e830b17dc39541838e2659120bbcde521123e720b8c4e709d225420b5d1db23c614f48ee416380f651d20aed5a32471056e071842f0191055e0d380e282ab012ca4481c482a71f0c14b930314d62a341828835009905463ce8e6b1cc105362da91c0828f090470c86d4827f035c17e837d02c629da09cc49f04bd048e38486092a39047e08f81231816068c6154123833a0684636411f98b2308c0cf8d1a822f1f443e9410d879227c414a400b80162952084c00b1e45028e00580a2820b002c79c40f58016332a074c00b1ec5038e0058e1281c3002c07440d18016244a063c00b054d02f6005813e8177002c75640af80163bb2052c00b1dad02660058192812f002c431409380160b0a048c00b1015023e005880e8117002c76140818016287a03cc00b1d6101be0058ea080db002c09c406980162762033c00b1d21017e00581b880bb002c746405580163a2a026c00b0eb500ae005802a807f096412d845f00631ae413b40278c7200f40b5401d92060dd2005c01d0016009c308801d007e009c3788724801700c4005804d10ce10a2026c02700161d543a38dd110ce1fc419e91d2804f00c4013403f8062291200ec00b283a009c00e8b4a8063002ca0e402f893a289200bc48106c5002e005801707361cac01340178016184400b80278eaa1d3c3a38759004e3bea012c0dd1e5a3602011c60b01f23c1a00bc39b001500560e8842318ed002e005848709222d2c1ca8ae4801728fc1bc800b171e00545a5801d0de2005c97a81970de22d2c2e596a11b4629945be8023166a32cc1584023894a108c268895f06ca0894ae28b5e802f007424e80d0802b002c5c78015092a034200ac7550e9e1d1c3ac8017048611b400a838b004a10d4017401584821d543a380150506008c3f8810515ca2c446e2401780162e3c1438b990062005c26d4031947e0de43aa874f0e8e0a143ac84d3097212f425d8a2d166a00945618435160208f428090c721960d542de400b91422d2c0058031007d002e4508b4b00160e5454a8a3f002a008c0828ae501a63714143803f913a2e62005ca95047622845a58a3f0eaa1d1c14280150506008c26a8495092e2c643f8810500162b9440b8b3501a623a41d0908f20fa420c83f831707e22532018c24109320a1a017cdfb1bfa4ce200bc44501a10026311870f0a623882000c017243a00248fd80010aa6486a000c017005e00240008583000240a400491fb002e48743b180311176230c9ed89d308220152018c001205200bc00b921d001247ec01885d90a5614b490d90dd00b6382c3449121040e0844aa89162806300248fd80012052005c045921c800f13c413b4001802e487400491fb007e471490d95d1005e0004908856d241200fc44891c480030004910803123b200fc8e28007235e011c1418017243a1e4400491fb1982017448b9093241243740b480bf07a60ce403a9477289a17040d64001802e487401f91c50f2200c48ec802f001247ec3b187b92c7227344e590dd26ba192c904856d24221a7c0009325054500fe01891d9005e005c90e800923f600fc3c792090ada484402692210b36135c033404d802e487401f921b0f16488c00491fb0fa21ef44e6935d271e0b2c8d780411b9e020ca418593061e4cb4912403f801247ec00b921d009a1d8c3dc805f24223304849935f139a4d749c78593005e486c3ae803f244a448403691af016e020c187804321ca02d4acc405f801247ec00b921d0ec627349ae84ff0c62272c9ed802f0ada486c904875d007e428c912912122c6089c3d2818b271646ba026c00923f601040334031802e487400491fb15a2486a017c017243a1ef4040920900de00248fd802f205200d400b921d0ec627344e9935d11862f542c9805f212601a4908869f1352488486e85e924461e2c01891d90da22b648e24031801247ec00b921d0ec600c40268e7d0d1246bc0258f17224101a6017902913964c64040920900de01a48ec80310bb2175c167807880d3274c46180812412002403491fa80bf005c90e800923f600bc81489cd26ba274c461808124125584a87805f2421020600491fb005e40a400b9541243901be0179029002e487400491fb010201bc045d5412411020600b906d243901be037921123d600248fd802f205200d400b921d0ec626a429490dd22c617a4911878b0f7627544e6909326ba486cae48bd7224247141428f2280df47ac00491fb005e40a400b921d00de274c23d92091186) (q (ReplayFast.packedGroup 6 0x1ec0968189007e1b5c35386ad0dba4cac0ad403f807e069c0d8819709c613a4273825f0c8226444cb899b133a261445c8187019603dc0998ab5037a2a7a099c0f701ca032c0b881270132562c164821502662dba0c3c1b3034e06c40cb8171063e2b0458b8187058220bc5998229079a2e945a4431f834e06c42728ab3039e0b04450889d155a0c167068aca8583049c55f425f82e22dec55c8127293e0b0201fc171007e2dec55c825f273a0b6e4508b4484bf03c4072825f059100fe0b8803f16de2b0416d80f101ca04cc12f8b4885b705c427184e92d0e096458b849f105e2b8c148c63f140e36da099c17109c6139c06580f101ca03dc04c8ae302661f9c57f85a91c8a5aa201fc2910df613a427282c92d0e0b6c4cf866f039e00fc18242db89c613a44c9863f105e228458542c981e2039418280991ef10a4627184e909ca139cac6939d0d72032c07880e501ee097c54f8ab50fce16a44bf899d245e227442089ef1595097e04c8030831301ec0968703047a05c427184e909ce0624995968717c21b5c065895312fe583410a88a115c606f45b7421589c6139c56b81bd16810626381823d02b61b7416782150932077412f81892c562c1a12fc49922f22caa0adc17116f6062458b412d80f605c437b82c917ba59c407c932b1b8253340d3812d02b62b041488b7b162e08f40c4415b85b60c12096c25f08be049c1398f1f03ce056c04c4127825a049a0c3d6c3030e049e093802a85b71bec167c23d11420b3a164c07b05920b6c5fc831991422d32182c8a115590b6e16482db060a2ae4a6688a105e22d12182c2c905b61bec88294cd11420c147598188860b2c2c55282f1897a01e216dc2c9047a1bec37b86dd042a077488288a1059e12648bc958d1656065c0fa42cf968a062458542c982e208061008a3a85231bdc0b887010e062e5c560949f0b0e5334557806e840305c4060418989c613a427386e3105e06220fac4e309d2139c36c829080f701ec5334187825a07d203dc20103a601ec53881d514fe130c7d0407b835a08040c381d303aa01ec45081cf155a2c8c261912681a300c455c407b839e074c2728ac5097a09cca4b82c101a201ec8ff42c1913a2e0a15ac89d148d080610081ac854f115420042018df61b747598214837b1f9c2d440f58e3203d202ec05d293d06e63738b6e82b71b140ad405d825a017207ac499097a03d20c3c171030e06e41008a9315820a9c0de82b5147506f60b882c116de1b8c16486b90d7e06f458b85970fce227c571862d169106f631895af09c613a424e81bd28360b3c4c88641032e0f9c12c846908e203949188c8a859f3acc17842c98dc605c427184e909ce36cc57187e70b2e2c5c24e8e3d04be065c065864116ba16a2160c171056a28ecb38889f16910ad6371817109c613a4759802d05e22c5c4c881a10c810a9e27191f0840322740dc4031897a00c4ac641c3954e26d20dcc18717362b1437184e309d2139456f8841035a2284917899f132619040d08b4d154e2c6a0d6c1711721064e0e7949682e3064c0d68171030a070c16781b915361bc44ee958d0196065c16d84e309d2139c15a41b9835a3d0454b4193835a05c41678bdf03261a345b38f41150906b60c98171035a1c0c0dc8201054e0b040e98a6c8583070c0b881ad0372080438182a703ba2ce425c81cf059e1b9411d843722f211841828416854f0b3c372823b0429080638182cf0dca08ec0e183051ead06e60e182cf17be1a343478b6714b65a746598b0d23562c920d6c17103862f7c0d68b67156216ac3a08d9a835b0b3c3468ac502e206140e182cf097a08040d68dd116065a445bc8a47164203540dc960b29e508060e18d9b17be16ac16485dd030a13948fe41ad859e0804536417183860b3c27184e903261c0418f823b0dca0bc44c8831902e21a3416082a70c8218fc0e78847032e068c41489471552369455241718e0205c44cf81c3059e2f7c5588947039e0b040d6868f164a58b452d431983261c04167831f0dca08ec0b888f705e223a40e18bdf096e2ea418c8a5b1cd24fe4592967716190c6618f84b703261c0416786e5047605c447b8ba905e226444bd8249030a070c27184e909ca1a342b082c1054e190404281cf03ba21040cb831908a208b218fcdd10642064c38081c3059e2f7c1988b5715161a3437880e9063e2ad40c38a5e86630c840c9870103860b3c5ef84e309d20ccc11e833112fe260c4ce899506721bc4074958d1562065c19ec68d0c810ce60e182cf17be13a42728a8514e21a343948946866306140e184e309ce0cc2199c321032606140e184e309ce0bc44bf83318b46032c4ee8a9686431b5cb18431f83860b3c27184e909ca563424c819722f219044c8899d05e219b411e884715510c660e182cf1496295c0d18b1514a50c1642082a68327064c5c442f189d2139c380895285b737445bc42a789d2139415342cf8d922dfa160c70104290ad637085a316ba19020dcc4e309ce035437485a28327070c3838745030a0b0452682cf0b262f7c27184e703723614b3a819315ba052427184e5150a2a44525808d0d360ad20dcc59303260b6c1788a9709c613a4273823b01aa06e2178c70515890b6e54d84e309ce2b72167c7070e4e1bbc5b941c383862d3210ac4e909ca0852164d49f0bd2) (ReplayFast.packedGroup 6 0x52161c25d2c6631e20ebc1d703b74d9c19841d786620e0c12e80151806355c63c8dd11966350c1618d0b090e35ac92c88ef11ae24744ae831909a2338c20e841f1a520a5c0dd8d7103ae32a4265835683af4964476899511d24c2c06a86eb170a081c08c8f3f04ca270416790990d5e073c0eb81db05fe17ec042823306aa35840cb84f71c9e20a4322438387060cc61988d5687073d0412ec25d1aed09ee40c827a84bb228412e42c3894e0b0a1b3c49f2b0d09761b3825d1aed0d9e6ab8d7706ce005410a8451180612fc70680c118f24d8465486ff1a16338c79f836da9565af21b3cd77002a08541b1c451097a3c841abc9f9010254ac03c4351a69e4962153c2a701ae035462742a799ba034c6384275854e099442088fb26162c74493895b0ff609d2153c4a90846074413288fb11f24c2c493893f12b60a9a044c70d09963c3c44c4015986a00540449367066100c640189e306a10056044801504b6227cb048d78801b00c40064355806222a2155c03105550d4601889ae869f00c44e24339806222ba199c031114d09ee0188848802b0224601825b002a121c6b58d0b1dee129c1bf88d7113e25746bc84d11966108c6a1401584f6121c6548d0b0966046444f837f1af232cc00a8a8284f709ec198c89f1af109ee6598c79099621fc38686f12a9225842e9949e811330d4044827b1aad0596046816484f7096c6e8827a864329e4b2d938084f709ec63c83211ad6300c92c88e926164d9c6548d791f36284c6a143218976096c601870d154e583cb0e832101aa034c66e427b980631e412d833104f607166548d79038a342a13dcc030dd612fc3858f57221e21041998d01194234f4259811903a209940bb88f71a46235c983839504f50cce385937d0b560414601925911d224ec7ab88410e16443c3e38339066632a219cc445107221f2199cd2914b2350a198cc0318f2096c38684bd154e583c19080d51ad50c860e3872d0fea042c847906b033a395a0e2c50111ee07146b5431f8dc620bca54431986fa0bf453b430d81aa17ec34d8e16860b12bc178c1d105b7067cae742cfa5f22a1a044c2cf1aae096c0bf8c0317be02220b0c39514c502267a089dd019632a437893cf0bee35e46b08d0b011a0464044900b02c10b3e12d80e91aad0b263758de484b7096c6bb42c3894a33ba12dc8a104b6355a15ac0cb09e6168a13ac45706bd096e6bb827504f2096a13dce5524b2337213ac25b042a070c61a8fbd1a16350c63c8493154e31e411d84ad04e634a447483a1129a0bf4a528ce284e734a41838c7884b735dc12d825f9142355a12dcd7704b609769b3821484b7300c10a8ca904b6342ca528c03082a23ec49388f70966046424c8241047a12fc43f8ce309220df455082fd1ad622ac1af9355073e1fec065847d14920c342fb871513c1096e61a8d0b0dba105463c88f711ae5af46f28ce31a52125c114c4bf2cf9085644e8d7884032c54a208a8e80db131c7bf827703c201b20fac8f711f222ac49f94c681031c5404041ed98224eb2040c897109e02020f1c44b123d06fe1c5923c837b038cac141ad8eee04120c9c7810a29056e41d8da4806306b444e8031173501ee7978ac9010100c60de807b035a2d345268b890df606fc420815b158a064c018415b835a1bec27484e502b506fe03d8d7f169906f6b598b368373216c428804c835f217c58a41ab8b0e39ea018c0310dd608ec27484e509ce268202fc6f300bd062629585870c0e45a20b8c6f70c2a09042c3870f0242141436a812b026218ac01540678e26019c13d403182e200c45c841878c0e2e9a0c1c83b10c9056e0ee8e69241e19d2018c031152d03fe07680ff005503d629995ba81871bdc2c38607024214148b980770056041405f8bf6806300c444e815b0186299c34c8b7e81871b74450871d169a1264b158a6709d2139c34e86930186060c5268abd01ea2cba0c1c4e909ce2b2c59c80f5847a1adc9d640c381ea2d9c0618b8a82b722744508b9b1c1a2d32096c45325e1030e3898da30c461bd4120812d26224bd432b825b106e117c23385091e2209dc0618066825b1c4c31181af037e04b43558067005614bc0c1412d8e26188c37a824104ea4c4c78f806708de5402018c031113a06b2068c49f2c8502664718220806300c45cd807b171229345a6407b82e222845c8403f89f6002c12382451d5204c41614031952e01ec096803f00620c640d6403182e22e4404c939d17f2061c0688a41030e2dcc37d939d0196138c27484e509ce17f42d1897f130626744a98995156608f431f81cf105220bc0188de71549034637d80cb09c613a427284e714722db42fe85a312fe26744a9866f047a073c0684099813205c410081b50366065c0c386fb059e0b6c27184e909ca19044c8899d245e2104450889d155a2b7c5a94099836606d40cb817102b602645b78b6d0df607d444e823d16f226d455a415b82e228ec70682b4813305c4060818709d2139c37d85fd0132056c11e8e0882b72274182409983620bc201fc12d00f600fc5fc937104ba536c230845f01e2039404c815b030f05c436e81b882b7032c0b884e309d2139c0ad8b6f15822b8c11e87030fce254c4bf85a882b7032c27484e70df60b2411e88a112a625fc10a413383c607b407140998356049c04c8272807f))) (q (ReplayFast.packedGroup 6 0x4549b3871b0bde50ac08a4653913a339a328c7e71911193e5da80dd178915e65de80d7188d04be2838578825304a4097802a8c7b10f41c882b9016a354a1edc60f07b5189637f86248b9b37946c08cc486d326e44dd930b11ae4eb46f28d12822b0da45268115027f2274687411586d2293444e8d6f0c7a030c44e83690b9a0cc409f8cb10e260454673413f9542339a08ac115027d192637f8d2d1a9206744a246479b0203743f1463dac0e0da21a0c4932b9e2a1c0cb80cb07c651cc1a046258d3237e2310c23b11e25ae2205c5f90815187e06b8a268a53124c294409d813a060207ed0d301fa485a30cc13126ed181e9c386068c2b2a0c6c08cc88c0f2f0c6c08bd88b9b17f46034115822204522e5c5cb01aa035c62145cb94ea2ee21b4c8a106d103ae74480ea837b004c0de41538892054a035c06b0b99170e2e581490b8511be245846e8c0b126cb33460391021892209c4b1082517be07790ce8ad3030c00a4229892a08a2147c569051d015e0a480568bcf132c54045e5883e4c322f0c483125117363ce896a8827075420945618dda3be2274c48f1ebd102636f8720870f1e4c3ff43699aa20e1c1b483c58bf235321b4c3870bee1024077870f0a56532c42b81a51c4652dc315862322e604e44039175078a15841b44409870e380c20444d7833a573a204c3dd1aa21c4c2fb85f91a9a2fd409a852b09d23b7c2f687a70bbd0e1e45080ef0dba135c6148c9d06ee128c2348a3510ae4efc7bd81d11dd621544038387281a02bc20481048557188415545cb99f20df466845919e0620e4026430b8b220c2a2e1cdef070232ea2e0d3650b8256ea1aad52f06a917069b2923e8afb220c91d44e98a564254295870f1dbe15f4aa684e88b7f13c467a8eea8b671dec1f340578006015c3ed8bf28b63083c8c945a9943a4cd22c2c6230b52161405c45a98092011432b458580e201d4b22405f8e1e017a2bec52b2a6115ee2db833e8ae71c3c13b81f300dd15be44e8d648acf22746ba45658d761ae471045618af214bc2c04537815e21da0dcc87b037221f2297c0492b7d14a62468c5c8a4f517c7fd901904324082292d2472066086c10c8ffc8a231cfc76a450d9bb2486431e91f08a1736748ff4509ac0a0cfa281d365284e1a1227cc019217913de22785c289e31bfc47a841489df596c9e841b98f0606e2274c7d51029139e0e781ae8187139ca0e80c289cf0e5406144e5903e5012075c02b01d60322271c6df0d2e3842237c3a1033a5122214c55f0aa6411a205c69d1dd5030e06183c991422fd2077c8a109c9030e06188a109ca21fc701837708da0f2407784fb0dba11bc20540ef90ae5ab470181210a56388c03b8799285a03ba061c8a10186139442b8377146a11a4a068105106e10263e388728187228427284291e062284aaf83dd26ce380c42b8377146a11a408284e3116e27fc2258e2301861022214c4d71142557c1ee84e5081728d4403837710ae4d9c9df870f09c627fc2958e23299606941e2862b081610a48ba44e5913a356a271cd55193a134c34b86ff11e9135e450889d1c06356a1d9c1f30765134e67c84151939131e6348d55197a30a225acd331a6213d4697446f8bfe3532204c8571e0612d442b8e230e223c0c20484c308dd0f263878f0310ae3d3c44b83c90209130ea3793c4896b0e9c21988b7012d12ae41c847b8f8e21f21dec83d077911d6311867f00fe5202237c49b08920a5c19783df020a226a230c7c91c6d115e14b8e5288ab54fc8ed4435852e4cea204c52b10ae527c26596ad1c462a64b5f8408877f216c1df442f88a62b22214cb930d09109e41b8104882f105c213853d1b75109e90085572039105e8f691f30a96406a208c0470f0d00ee01d85531de903be387867f0d76532c44980ef0b0e17ac5fb8104881721ccaa1857e87ef107c1fb43879aaa1a6461441019b7e01240b540ef8bae1774080838701de00aa204c81d1d3e01bc2ee8807020a142c1e2857884d722c45e08baf033a2fa2080c101101a215c38794cb0cfe04141eb851118a906b63bb851c827314ac8b9857b035a160207ec3592375030e42b8711093e14aca3194cb0d7618ac061813901fa09ac388852b2996215ca5b871b0c32201c08283c51072112443c43f186fe30821eec5fd1aa10506219814087b31aec92143d78fda1fac0264387870e00aa1eac3e710da0f7a1e6c8b71db10f262348449116d0f1e25584b519d50f163e087c500990efe31180af03720ef628695f4870f3a24ac041e183de0e1a075c0eb03c1072635985a281fb127c35d862b02724bd407e81c8876f01d441343a386020e2419d438b8a661a121c3c1e500550e165268383913a32c21abc1e5034e08c21aace8908f90cc644e8c0685ff0cec19f87732c050b0e44e8c38854f105408c8f3084bb4b3444592ca83c303f401541db909e023a0e2c7af10d100560e28379002a59040ed8c0304ba0712003c1e1034e001a12ecd0b06fe355a0ebc48b04a107160eb82ff038a374412e41c583ae09741618c030662071419880150e56092460184bf0e1616acb4e96972c1e177424b810b054e0d5483181191a150d566508ca51926584c6434331802a114424986eb0492300c25e92b7092e0a9c6b5833104a6065c11b80ab00f10cc6477891d1a160c6467142ff8c66) (q (ReplayFast.packedGroup 6 0x9461b48c3704a230a2152c68d267909466178cb304a2304c15a8c0d1dfe2ecc77b88ef123a0a9460d831926ce3082152ccb3056a30346178eff17663bdc46b895d0996309c252848717960fc4268841d083e3094134c4ab0101094661782510fea306c3f38c1b196609a4b568c21004a3d04606426984c6309c2618c3484a332cc61384a5185e1b9c243825117664d9c1f88c2102320a9461a87031cd2005c47b8c2511ae264c24d8ef7181a1bc4ae28c2d0bf609a406582611d32065c19e8c30854b21546598c27094a28d42418857100e073c13285e5261630944ad85910cde1342128c2631966309c61786e7090e592c60682a5184209447348c35146a0ddc308880708be0f9ca308c2507ee30c2128c23d094a23dc98588d712b6094412780cb032e0e3426884c7184a0e849fc81f51862073c0ee81d918690e3620f84c718490a96b258c0d1966309c38584c906020e34b5696a51012225c61a8069108239a47cc88f7184a235c24d82a529420942261c1ff03ba457a19ec61d09ea0cf21f3c8551966518451a848310ae0ddc7818591098611a408288730ef20f9a263c49b072e0a5c99a8a1b0a1211c42d942b5821e380c37882b48907215c3918a4288cb215c52181cf0e450da661c889f18510a260a18135013e0a6c1b48d3f051208a469242898536070c65186ff051207b2205c4992c550ad638c84cb10fe527c2f189608287027c0a1829b914235420a1c2b505361c6c08a960704b61a4c36e8135013e3ef46928d3f084207540a1429b826a08a438d81152c0e096c34986dd013e0da414d840b013e0da469f440b9a4a10840a1c14318e50eb6210814286d35acc09a41438286379215ac229026904363b7810c853707540e98c9884e706740cf8d20826b027c097c89d1add044e5f780d3198d027e450809e816b120c253878c813f027c05a811304e6045412f812f026a3342139c71b0bde17f477f83c8826b1f9c124871b0bde3ef454181d515be210434986fb021e1c6443f82430db61c844dc89bb133a26047d986711aaa1acc30d86f50b4e1b5406585e31e3d04be08a80b504be044c124871b0bde027c7de8a8303aa043c56f87a710821a4c37d871910fe090c36d8055093e0f242fe8721137226ec4de899d13020d947d986711aaa1acc30d86f50daa1f542f18069015e273c3e3829b056a065c4f584650442107417a4113816a027c36d81150e3617bc12f84cb15be3ef437d8693108231a40898cd11b0223a447688d7133a26544dd87210bee17e46a68d37010207543e385950ce6355428f812e822702d408a825f0d261bec36d8113079217f439089bb11ae49646344113813e02d438d85ef15be210408a825f1f7a31a469b81d50226131c6aa88e9133a2bda089c71b0bde3ef469b825f0d2607540898d170df6132c36d883b0d0a1c842fb85f91a9a04d404089cf0f8e141c2c184650cb502d604f93e7016a027c08a82730fea0da434983ad0bfa2c0c0858bc317b2041c06e90ba875b3ef434986fb15be2104087871910fe12f412186db0e361c844dc89bb133a235c30a81d50ce2186c581810b0c0e113c85c85d101021b5456486f886d32c0c00a4273a94a02d604f8369022a085434986fb0d4e02d413943698bfa2c0c1984273954e192205ac6a7022a085434986fb013e1b6c31686890661027e1b48273075a327408a825f03a61a4c04f87f519a21f9cb5981ff2329027e1b48273075a327408a825f03a61a4c37d86db093e5acc69b84af08163bac6a685f70bfa0f249b3885501ee1f241cb80b5013e4ddc17b8ee5083a345c65c8625032e3b6c6aa439389320e4a323d607002916fe9b38ce884e70da41398c9d022a0da4139825f03a61a4cb59865c84e752943fa811504e61a4c2df8c892d661f9c0ff8c9b03aa46522dfc2730452074c37d84bf0db61c54b59808113de16fc42088f711f2113c46b88b30c8e2bdc0f68ac91a4d192636d87211376235c5348d811985191e5418de51a2116fe9d68ba909663d32139c4bf195209cc33a88e926165acc2df4273995200541cc94e3260e16fca5582728b7f1bfc9d68d42828706740a143698e3617bc1b485fd2c0e0cc21b4c71b0bde0da424c8383022a08540e986930db63bac25984b72152343a1b4c115042a1bf41b485bf0d4e227433693c119cd16fe1c1871b0bde16fc31ec4952c55173624886468b7f074c34986db0b7e17e42fe856f06621a9c31e889d1a5a37cc68745bf8db61c8477589bb096e235c2e68c7c86d30e0c08a821503a61a4c38d85ef0dfa1b6ca718649037e0da42fe833107321a9c38d85ef260e128c5d488f71406235c2358469088a125c0e986db06810da638d85ef092e0e0c1b485bf07320cc2324c3830c921a9e44e8c7c8c931a4c44e864886d33bac251909f260e3bac25b83688d131a2492c46a593461ad433846a183aa211c7d9469fa6ae3eca34ec4b31e79165611d85948d1317f4af34687905e530a342c9bb11ae494c33fc1971b0d19e60ea81128c7718ec4cd41138842044a1b4c7211dd60da42578c628b87170cb714055893e03dc02a465d83fe456a02ad497293e2aec02a8258856b1bd413082b50cb919d663c8d8119c519be20e887686d326ec46b8de506d2325a336cd491cd232c204fc131013e05f2331ce030bdd195e00480ae822b) (ReplayFast.packedGroup 6 0xbc624a967e85130a24161822905e10f8e3a1873f10d10e6617e85cc851301e417886a101da08a414484450df60e0c25981d3073259c435383fb10760f8a221c6f30b0e04c409580e1098600aa1f1c445092a0e6c983846907c610ce0cb95ce87f71b7c5d488f71326159c6a3941925dd0e66114839907050ef644e8d4887330cc408c84b317524c2c4dc88f9116623ec49388f711ae074c144924d0ca60bf41be96bd06b61a9c1cc83bd0ace3a6472e80cb0ade023415343bd847a1bec36c8ab30d2e526c1fd8e6c8733074c25986931a8e2efc2b386a91cba06942b740298052403a1c2c87f0e2a17ca178c0ed0d4201e40b286610d261a2425981d301de1a2436e8eeb0bee5acc0ff88de82cb228461440db81b639a2076c0ed0012005424a889d1af2111425f839b09b104562e485f0801303b40048593022a110c350838502ca583452683311542194a0b2c38b0185026e09791050d4d0026004838501da1a84b06809b149a04ba04dc0c30dfe441452683311e7e194c47b88d72d7a1a9a01fc3a903665a1c07280f101c6078404d822c801303b41c28165022a1a8417886230de63c0c4d38009077a13cc0268883007d0bc65268567022a12cc52682c32ce21bfc44e86a705e2067c6a484e72b9d0e2e1cc84de82cb03b40b286a086bf0df4a294165949a030c08a84b30dfe0b0c1988f3f0232194c47d82fd06fa249c1af87fb031215bc2ff8164870b03b403c838480471bdc01180f909dd06962ff84f082e310cca3840ed8d4201e412f8f030716228407786890dfe0ddc236887f146a13ec25193bf1e0634dc6aa80ed18d20bc40d28c2881db03bc344885702e203b4614417181de0ddc43f8a35277e34dc3fd84a311a223ec493817101862fd42e18cd10232514a344c8a119390e2e08a844b01de03fc51a41a5889603fe3448a7281db0ea424e86f7199e06cc13080ed01fe07841c54171893a05c209cc1a50c1e1b2c09c46b58e1e182cb4c46af83ba3baa356c0fb26691a5e34b85ff0e411aae058965e826706cc0999686827302cc09c41ad835a1602350cce904b703ac114813e80f301e46748079027e08a412d4685a6b25af2075c8a119f101e603c8b0304b501e60758079114219c41b18d1689d303540698cbe81d703ac34294a504b701e40f4c8a11a2d03ae03c8beb00f2309403c88a10d0a1a8426583770e36050c159825b18ba330c36f86930df613a406996bd0fb623bc47688d711aa26544dd81e90e4217dc68e80eb0b0e2e9c69346a18386345a342c0790ce3227469641e983d22b1a159c37d198507a62ff8bea80f319c42658b3d00f219c4159868480f319c43428ba10d0a19c41ce81e913f2132ca9980788d3f0e94006468990720412342c67109961c649189497010255ec0c5832e830735540c18d4c8ceb1a2c3488d4a862b0c546004671954e03ba337c135058519b61be84e88c9302342ff816681d7067c44296b4818b128406240d181a236cc1b381a70d7a03aa30ac49b0c2918b6021944c89d30bf42744615889620ec53095c310fa21dc1d593f48567132c04081e3036e0aca303c83b0382361a1a5c23d03a207d4132834d069624f20c8c191268113ae25484ea8c073ef42f740c5848621fc265810f15be527c06294968bfb0e8425694b521c10a1637582848bf308dc587887c824f0e6c09345e39dfe17ba1ebcf250c060f5a093c1271ab117262c386f3276e50e49e8417b8c1659842ca817a824f34ac2f78379072e0e440939497021e2b7c7de81cf0ff621046788ce51a1a351417e89b31282249c7b241718dee05c2093c5ef2d660e5c1c881268b4f10a42d340c5818a2492214c5c908520cf22e4c54d0ab2156c82545c5a42a409410b911a8b67445c88182111ff516a682b92d70a8e413a2d3ccab20a9163e029851887a75984015407f80fe07f2093c12719590c5638086a086271c04209884703aa1a7a188c313062a0c4484191e507a64672287c0b12645101e0ee84071cd105c60b88dcc8987143c2e2438d8222236a160d67928a505c638780f90482161c30581710b91079e3478dae80cf163c0334127847a0e32075c0f7024e0b040f380ea8253127c1b380f704b2130c0d381288b2b04c4015438d9a1a3394695838d1a8904ce099823082a7112c1cb80b102a5141e24f80b106ce03dc12c8303034e00ac098839702f1137626294b882a7054c71544c781664c82261c0b1072205e206fc33301bd06a60d481b70055066630781988957023cb514097815e425c43c87c7012d0fc61cb8297088e16a2181c3032cc10ce6306852b0653508c4f942b599660ad204ec1310139025e42c8096823720bc6f440db847a0e343f3837b05fa121c25388f711fa246c50188ab0bc20ca49d98db7074a047408d80db0ede0ce4484829487cf03749b58d80871b129c20f83a11c7e02d21b4d1cf23a2154c8e4433da58e4b742aa905684a345fc3349294830b20443d88af482ff30dc6178251030a1fd460d87e72c7e2ecc06b833d18260da437884991dce435c08c817f18410da6085908f06d2035c06a8c0886d32e7c06e8ba2830b30bcb19963f1766125c60680d506d2304c25e8d9b022213741bc8185059d0da6b1f8bb3181a4964474930b092e0da461c8501215230821b4cbb31eae58746108e7f10ae30d219ec0e91e51))))) (q (q (q (ReplayFast.packedGroup 6 0xbf4a4f8e9d0719005e03d86892d66069c9b3807b04b6008c1e485c3002e005451a87fb016603aa00bc4af074208f403d8e69002e23dca5a8cf880f752949b3815700f62b7c4208fbd03862934011801505821bec0d881430d2603140b984ad022a07542108f9d18a217f43528942818b1bec6648a8319e619b407c84090fb603140c38d3a8363303460d8c210362309a160c02317862ecc08a8bf082af0d8c03dd4a526ce01ea059c415023212cc160407b81662934011807b002a383412483411506113c52681ff0df61c544f7884102ae07b4610834d1835055e6098c89192207542108e710bf902ce205807ba94a01ea051d2f903ad01ee9b3807b0046293400a83410dba5acc05183251881028e0518c51069a315a051c0b31be60db460d407ba6ce008c526801506821b7424696b300f6326c6208c8902ae324203dc07b06a60d340518c5686a7332467091ab18a10d3620a88f7096608f41b686cd29690d06a52936700462f8c5e78a4d18062f6417e84b309120a24b598bf0851308f4310425f8d261bec53441b1891608ecb5e82fd29210656345834082cb0e84257840682af0bf42604113822615e2011d607004503860f081950055017e64e86b91aa9008e011871b0bde097cb56805f01da07a202fc8a10e36008c12f86630d121bfc2f7837708be4efc0d388570e22055c02f8165275a189447b8d5511ae076423a830726ea37340cc405f82ae1c6c2f7802304be0ddc251845f0cc61a2451a88570e22017c6aa8a2503321ae40e783d90d0618a431581050c160a240708bf682af1c6c2f7802304be5ab467c8663277e069c1d086890dfe08f41bb84a3146a215c388809f02ae06642468139078a35342718d550c460764aa285c1039e175c2f482672372434447e835308b9055e011825f013e1c6c2f7837708d6114c287868106ae07bc0d8815707a5008eb03802301dd0d0625786ae865b13246f681bb11ca2b6c3c284aa864b304c08a8c9a83eb22846aa41e3acb22bda011d3672c0e008a0b9cc2118ae0456349867881671b7c6108cf301661a82062c6df18623504059c6930229028e6488cf30d4246ac68240238046066405181f502ca1a4c36f871b114233e468b81151be634dc301868881471c6c2f796b303c61a441928689034e077425780a30046066438d85ef0df6198445095cf0c0a35340cb80b30e2a215430781731132224c062846910824d942238d1707424fbc20e83971aa505ce2f78855100e05ca0f1c3250d12069c0ee802303321b7c2578eeb0bee39a447c88b311ee280c46b80a30e3617bc37d88a12b9e065c42a832d100e0e5c0f18d17235635541eb80af08a6393c1e241e3ab9e065c22581e309360204757846906810cb638d85ef10aa1c5437d889310822bdc3398d550a3e0312192c71b0bc5028e38d85ef2d66008c38d85ef0146069c344819909261b7c73488f711ae187c127425b914233420d3c71b1ef617ba0ccc8a118d105d6145959f0b8e0c920b9c0af1ea103e634580f8823739a40ee823d0902005c20f83a102a104560ea83ac81f3187408d40a3814601e2062d2ed0bd602bcad340a3876a0312011c71b014603e4b3885ef00460f5c08a40238046028cb3881650e3617bc1c981f50cc205cc34486dd114233e468b8d55034220bc34e4173a92e3ef46e08133957650ba051c0230cde008c04f84bf07364d8a04fc29b013e0592011c0232c1a03ba011c0231c1a0e4c05196871b4604cc5f081b3070a096c225953f11421fd414d8d5519a20f146a687e709ea4b240b6817502e6215487d928f045a0d34196926e8147028c45085071aaa1a2c33a80f7093e0d9c0d381988ceb0a6c3fa8cd10fce4852283c8a11a2e353433a850719a119d614d8d550c3a19d436d84f50521069e0d38258852320bc1484393a6ce0e4c07746059aaa1a2c6ab43c5878a3542239c3a900550f5e38a80fb0c161bcc792824517ee1fac342806929a2203408283d708e65032223c49b14c10f1e1e38cfb095a34e2010c021088e06a4302459582f2069e0d3848f81ce1652089c14902250f9e36c869681a3123c1f3405581a20152355c165186d1a1e22386aa88871b9497743038dc61a1a122c6f3048900263308008851304c435a41f5876a0a22076c3b501d904d61038134813f164c04f40e781ce0c0a0a1c2070285054625681f4821b14fc0a8403d807a043208ac7150b0e1bcc30582450886045203dc4bf08a201ea2bcc57918bd0c7636893a1063a4272368d2551b224aa2366c3a115051b2e2878681039e10ca35cc6ff2b9a4fe235bc45104691aa60e7850e82731c4429594cb0271143e058950682f707c428740a3836a1a02011ca2508c637040d394cd01f22f74305966102f6028c01146858c16110a310c3a11e6e39a207ac1ef01e9187e0cb868080bf21fc02f43b985fa0ee22f9c0b70f920bd49b2857e89830e84256862086c709e41b140ad836e02b411b438588962d8a122c2450c4e0e121b6c36d1cfd10c611880a10409024e0d9849d04820e9c26080931f1d04ce21881328b9b1f1c72c45c9a72a360a27dc61f187a3212279c6c30d721962089c0d5022510262ff840889df0ed414482f126ce03ba0c3c587030d10263428408857b0af43e182f689cf151496d40939fc2024a261c47108c62bca1fdc29d1f81) (q (ReplayFast.packedGroup 6 0x276c94f950f040e149c33087bf2195060e2a491e082e714fc9168082827f1bc471e40978c1604fa045c079002f001c0b9963f030631ec6bb8d2b195a022c6a2843f10b2005c38a84dd100e203404b408b800e1c0c25481dd07ee046c7cc95cf1ae634344208197099256ac44b808b09e5005e0038859087e1c0c2548d2b1ae6068c417861d1bd2573c34681cf1e1221dc6b180170f8a20fa0c1ceff02e758fc2f7416589ea1a348f841618e061b2a0abc89f18f9050e415866b000104fe0588ab6826b13d48fa412f8afa195a096c3af107d04562db95b48207169c2148103067a154496741038aba55b207cc89f1a5901b6386806c81df227c68b402d800e00b2076c0071a5503ae44f8cb0818b001c65640c3913e343a060c0071a1902ceb19809f800e162a04dc0071809024e00380c080f7001c6b94079800e3562011c0070ea1005e26283ae801330041c08ce0800f005c0778009002e001c03c86888013005c077802300f6005c00381e901661c7c2fb826326ce5acc35080ed0012069c08c81dd10ba018c8ad407b812602cc03d809b002e0a6c36d809f03324d9c00b80070d4203b427888b50d16032c74c81f4813f026c00b829b012602cc00380c28127008c059807b09de026c131801705361b7404f80c52d5a024c1968015034e06546aa40c5802e001c35080ed154213c412d868b0c0e355204fc09b002e0a6c05980070332027c06a8415218223da061c0d5018502ce00b80230791026e00b8007004601ec1e484ef013602cc24e86f70366098406580c28167026c03d802309de112c00b800703321b7c059825b0ad2027c01184ef002e0f2437f837f09e237c43458085264207d2061c8b5013d026e011807b09de005c1e480070186127497f86f70366096c13080cb0135030e011807b09de005c1e4800703321b74059825b0ad2030c278809e8187005c3458691030502ce01180170792001c069809b9492027a03dc017000e07a200bc01700f6026c55383828137005c03d844500460cc400384ef0136030c0df85690c2a1a8436e85670d1606942b7839508c1026e00b807b0ca60bc4011801700f60cc4277800701da1a841b68aa1013501ee1148017802e001c3388c9500f3043c4098078802f001c33894a5000e19c404f80070ce201ec00b82b3214202ca04fd3670d4101ee0038cc2802f001c0118bea800f001c0778017000e008c161813500f6113c5d283830dfe027c3298569020605843498197128a0ef204fc00700f6113c5d2838300460cc424c90a9027e105447c836511f6249c2598119002e0b0c09a86f7076a0c3c17e837d01660d6c3fd82a9013e17dc38f85ff0ade161c0c487c90a0a085423f81d305ea02141539283043d027e003807b089e2e941c18499215204fc259802306620df420a88fb124e046417e835b05520c3c37f8017058604d437b8df11492021404680cb0ade09843e480c505e901ee0038023002e0b0c09a86a70dbe0c1c47688f3126a282c03d83830486113ca0f8653013e04fc1c790a908c6119c07c825f01d600543898caf077a0e84210846f079620a408a831b063e159a08ac7d710ee16241df40f98dbe001c38f8459028a073c57483ad077903ae003801705861a9c0118331060e23bc46a941f0ca6034c324856f0f92027c09f838f089e059c04282f90a4a0316587827c813f001c01183310d4e005c161807b0706507c32980d3060e23b44ca88ef11aa23a40ce848b0dbe08ec09a866d05fa0df43ed86490ade061c2b38699000e008c181882f2932005432183bd0a5607e430d95ba80f7005c00382c30d4e0c1c474930b00460cc420a88d1027e34d41de4017800e008c1988451002e2fe4b4a9641174a159c25184bb070604fc37f8415023223ec985892713720f9c2b7807b2c7a194a03dc37908a20c3c17e835b025a09f41548b0f14b9005e31980072c820de4353848b0dbe008c1988451027e01ec25e8d85256e085424b865305fa034cb5e88e911de235c9cd8717124624744dd83bd26260c8c00b84ad02220a2c2b7835b0552297203dc00707061bfc36f8023066204fc79f88f72616235c4dc865f2d7a075c9fc812f0ca6032c2b38569002e06ac2b7405f9892333200bc6fb0bfe1a443904007a6ce008c03d871b002e198c00a8adf10823ef400386ab079203ac02f837f05063dda02fc07b01d61c6c03d80070d56008c00b8663002a1a4c37d8adf10823ef404f83c91a6e1b741d081d5084212b40f18f9d1aaa250c4cc88e70e42088cab785f7010a0aec6a64017a6ce01ec075807b0d1208f438d8023000e1aac04f83c9082a12cc47b88fd11ae0c1c0cc92ff04b6122417e845d2d660e840d34007876a21fc00b805f0e322b7c2658fbd018a090c24f923106ce001c1aa40c580be01ec2658023002e15a40cc88a101f23554217808080bf4d9c03d86890046005c2b480c307921b74450848d09a633e447b88f90966235c45996b3034e0a24229871510aa017c06288411126201c08a81a52692353208ac5370c09031600b849f004615a40ee807b0792059457b83491aaa293c37a81b507ba0984065828c80bf114c01180170ad201ec34481a703ba030c1e481992aea197c02f8197053609142188236802f4d9c00b8fbd00f63ddc1d0810f0ff6096c2448023073a170c4508cf9095a) (ReplayFast.packedGroup 6 0x13646738cc90b9232ea0d6c195030203a42228ce303a6081c628870304c6573c122819719c2056c41d81ff034b0f9443e82e500510656b1981da8313188c38386ed10ae290c1bb81d91dfa1ea423686550faa02ba0c0cc51033a05b40ed8c8903021bb4b358ce7096e1c14b3a818919c5060662881db02da32240ce83b5040e071c670911727f21a3c34d88e911da338c66b930b126a06540c08cc8832b32cc42f8ce707d2073ca6f85b307b215b44f9418983a6573a0c0c3a1084229ea0b6c1db02da06044ba8ce10d3607ec66b41818e1a05b4628960f02f20054b628ce1199220bc1d0842127d505e63478ce082db31440ce83b5040e445c0e3897503b5056644f8cd082a707442f2414b82ce4bdc1254137871e035c0604117a0e242cc10c90ba81ef172c0698c5281af0e6c1ca838f06f2045c5f18cbb1ba2340c07b8137002a1c24227960f1a0a035c5ef8cfc81af187437380d71c9613d4346898313120a444ca892101d20c9c145814a826f374468180d72cea0ce46828cfd1c9626244c2892114120c9c6db831f051620a4074844f2bd5045e1c78395073658cc09b8d0f18ae1c245f18cbb221e293408b8cf3002a39548a78c90826f0e3c1cd83951976222462b8be301a635ec6e8810b01ee423a08bcaa712ea37440748d052c26340a07bccbb0fce340a014c0f70052086c10c8ff881ef40248c48217220d039e67387e71add029e3288ca2813b31443f38c72812f074c0ea8c9a811710841d0882f267d00860ac80a7072e03dc04583970162029c0ac8453012e126c07382971c5624ac5358d9305fe054c07987ef004205b408b87150bdd00860c0809d0042123a073c0b108a6025c07384c70c1e36d40d481b70a5a06b466c40a78162114c11a845301ce07840538137000e06dc11b413781ce114c0f781e1014e03cc0f8809702f204dc11b8051067e14449bb829882b3114c1c540f786ce02c407b849f0b2a09620a3c5cf0da904fe2ba80490a35049e10c812481f3222c3c980f910961cec3999399070d03e63c989f51362278c4e89539070d03be7fd90252036396c80f40ed832e04fa074c0ed01d2049c4ba8c9481d3349c0a38d2d024e325407680f901d203ba07ccd2701f230940ac8d290d1e31740e38b26828f049c64a80ed021e132c43f80f9184a0564694868f0e1a525c918957b0316051c5938c5c828f1c3437895490ba2051a0acc0ed031218c407c8c25034a317429481c7033e065468b80ed024e32546cd811101f23094b0b825b2c7e080c377841d17d6349426f837902b1096e2279110832b049c64a889f1c0634b207cc25b1a4e049c64a80f91a2e361469480ed097a06ac5f580b318ba1c34393872b0dde349406a9697092e1fd472b810b21761a340ca40f9824e325412f8d291b8603e212fc0ed024e32540d58beb0166317412d8d270dc6187466986ef0e56349477b80d511de23b44c289950c1a347434684f50562392a12dc127192a25d407642458e06074c16d4189acea349a093c0ed048a34a438381ab17d6062462e81271a2e096c0938d1701f2049c68b81ab17d6091469484a901da5ab42418f7119d109160938d1701f21c0c0d58beb024e345c0c48c5d01da1c2c122825b91ee235c77b8d252a5a062462e88f711ae3bdc692860901d909160d58beb1e7e16fa0d5d63f01d9049e07681ab2c7e2faa003c007024d05fe003817e8447001c9a6421f800e3c62092c007024908560038b8c83eb001c35141e9800e35da0f1c007186d076e0038ce483af001c68441c3800e35b20dfc00718f506d60038d448363001c6b141ab800e34ac0d58d2d0b561fec0d894a5198506c60c48c5d0dd65ae4474892326ce33a4259811906bd06ae0038d2b0d92349c0d581b119d106ae0c48c5d0356309428088f711ae3064b1e8cc28363349c0c48c5d036234a4372961d19865ae4474930b1cd2284c68841b1800e34ac0a4818918ba1c1c39386ef1a4a03541a88ce92c3a042c3fa8e57211d06ae382818918ba06ac693819f24a623a49858aed07d23e6c79f8d29039e34445198ce88357001c695818918ba3744692925911d24c2c57683e91f3634a40e78d1110be0b120d3c12f262106960038f451a55066621181d109520dfc08c8274832b183468e41898166001cb408d2a830f227c6aa41839a9a05be44f8d64817f02fc0b4945082bf42fc029832082b31ba406a815e829719049bd863e82271214a8b931c821b0524089406b80d602a626495da80d7076cb52406180ea14d2027d019233a00cc8d982ef05ea1e7403091db009e432c035818327d1013e003919d20323a94753804f23be15c405485d30bb616d45148527046e05fa027c0070f3a00cc2a2940327d225c44b9814902b24e3c4c69083009e02fc6ea91e50ed64f5c18794290b261802035c16f0296477cab9908280c31e7429f8061055e373a030c10d21961e74150853f0ee2018401988bb12022594726809501060a5427f80d7061e0684841806b2221043629f877100c200cc08684ff09fa164c0c388bb1202393404a950f01060a540a4820721060c3c0d095992222012c87241878a7e192a086c79d055d01ae025853f0e9204242c991531b9e04340358964815346748f2876b0f3a40640199573210650d41498bfd120224241f593db11864784054854922a6))) (q (ReplayFast.packedGroup 6 0x257446b8a0324a62a1c0cb80cf0c72032c036888701a61f6c22b8cde819f065c22591e11b6a18dc22a40adac2e35aa051c3790386112c051806d07020dfc66f8d03052e126c180833b2606032c3ed889f26b635bc414847b00d5028e22581c323c202c434090190e56185c6ae90bf0aaa476a04acd5103861bb4b35808b913e35ba044c0e9034231d2036c09b0e56026c0368bcf01162fd444f8089180d022e05180e9012a2ecc0368bcf013625d4600808b17e258acb62849718062f642cb8dd1278d022e05180e9013601b45e78975180220bc9f38bc3012a2ecc0ce84930dd6251c0e7842101160e842378933126e24ec4c392fb060653cc6018e032c2e301c37784b117fe041c20083ff0fba1f842d080d9019e5874422864505562f8a051c06d154e2f3a04ac06d179e12f404a969101d102560368bcf27ce2f0c25e809b2d2e25d4669849718021bbc5ec961317fd01b603680b3178501b604a8bb30136028c03680ad0dde1bb45ff8c012c26056a056d6310135028e05180ad180d028e5fa806d013621fc38580a3180632cc42b8f4106ee2f0c236816518021bb4aa29481272e5182051cbf50136046c036409580da026c04a8c0301462fd444f8c07023732cc5f88f99023621040548be281470254601870300da026c0968c071eae21040f680a2825b0254601806d096e04b45e186eb2b9504b604a8c0300da026c24c962b17e20c4c3648c00812b026c04a8bc30de2585c04d4095825a2fc40e884af012a2fd4036809b0dd606740bb95cf10821c147ab8c06825b02545fa809b0e0e01b41da84b9277e301c38284b710be10e43a2887b10ee2f0c3ba819d2b9e073ca40812c812b05645f8889f012905660368425095212341d0889f180e5ab45f180ed8696054a04ad3bf180d01b604d80e9012a01b4b508bc3089608f45fa84870dd6227c6038cb317e205e447b88d7150e03b460195650e06056443b8841049e065c47e8207095228f4197806b17c6361c7278bd917f60bf42f082a51156047434f41599406026c414883b110e300430e8f870b3237445ff40ff81fe290a04ac09501db026c0768c071e06290c42b844902da0562076c06d015b227c5fa40959766300c0368bf50952026c44f8c070e1632ccb078bf11802108c122868f178603b412a406d812a111404d849504c6073c036969122f25a74395846909762fc46038a6117c61c14600818b1806018c4238dd10c1a2ffc5fd953f1ec21a3427a92d51166509450790650159062e036969108d2590422284951e86026c03696170dde5a440f796a117861bac249969d180e1c14251846b039e065c0d4818b04a623a4985826d02225a2cb1e810a8317026cb0b86ef17fe5a845e180dd02b758f45ec406d9766073c2228263045201b40c58c07180607fc1f484b9040236940ad88f72ce620a4600899308862f0a04ac229180e12dc3828445013602545d981ad07d2062c47c8c03116606945e196732c3612e40e0831517e10696ae78197033e300441d81a4835b07440e98bf1035e300a04ac229180e12dc382809b088a12548bc96a1178608c40cb95cf2aca585c04a86ef17fd01b6420809b035a5a84b208bc31ba201b45ff41ad839e098c1148c07096e1c142228bb30316300c0ff8d4709723004b39815b08662f0a0c5c229180e0fa447b88d7096e1c1404d87070e8a2f0cae78cbd032e30040c0c83b2bb905e67348c0301363c0c521885710f605b643b87750209028e6598bf0812b1c1cb1f874517865904036c3790b2658f406b8bd9020e0e6202dc3a127d610740d1848b27f223b449a83cf08de0fac4ca88ef130a2354372863104920ed4036859301aa05b40bf96410e560de42fb80a302ce044402d80850066366c04a8235046e2304852818b270a08140e58661009607d4845406d87424fac9fc88ed126a11bc7ca88e926161b940bc81812c820de4b1e80d700da12b406983b883030e849f593f911da24d423783eb076a05fc61a86ef144646ac3468c132ab2184ca0a4179812605e43838bd102fd05e6049870717a2024c6a88d85149a59046518d6f0a02035a0b6c6e50bf613d406a81c90c89059626683f7113e35247018f7a82c30dfc6828cf307ee315a0acc44910f502b693692d306b243e2036c159191201b40ed962d183602b41018cd0815b4f9c553816d01d101b60ac8c8903b601b43ab8c5080db076c0ac8c890e1a09240368cd11b3658fc393872b02222a9c5ec86ef0bee03a466f818101aa306cb4982ce80db05646448ce31992076c38687272c1e1bbc6708cdf07ee03a40b08c1b089601b466b953f02c901b6225870d0e4e1bbcb078f51015a1f2405b88390a3a01b42fc85f282c312140ea842302f236ba0accce303b61c0c0ca8c51035a334425481591836074cade818111ee03a446b931d19c2573c376883b032e1964361824b19920584b328bd88497080c0ed4161890a076c73488f711ae285466f889f2c12339a0acc19518a206b4668848519c6076c0b08bd902b2332473488f711ae28546e88cde82b3076c6598ce7035a0562101ccb3131d05860d68cd109520654628816119c506b60ca8c5119c6076cb1f8bd9035a306c395964108a217dc1bc81fb81ae1c0c73f81d99be223dc04288d713d208da0d6c195030203a424a8445035a128c25b84af0966) (q (ReplayFast.packedGroup 6 0xb9c1b440ef808e01240bf869b031a040407782190842109425a9112831b0bac17f87f50b8606340c790808383023413591150a92152c8a341af8dda48da0d6c3290135069669d8c6f1a9a357c252811282c305fc036805b80b60584074405b98d2016c1868d54834742f4914418fa70e063c44f8d68832b4e1c837418d820e09ac89d404f809e026c35f9616809f026c0918b3d2a8e1c4c13b813b02aa013c121847d09b606642208d1482e7026c389872682ab1bc41388ee8809f026c194809b0e260664121809b0e2609dcaa385d3032a15cc19c9231167a5b1413c847d014a048c68a867b12ce1b54376953f076a05fc14e816b009e0f9443580ef23c2469488b921327be45aa077c0ef222a08648ee40ef81de086488591131c0a4462077d11123ce476c8f187952a49013e2fb817f032e05540c694e105de0e7418783430fb605cc077804f23b903be10d80ef202657cc8134173a3fe40848d291f102e646ea0b5d53f02fe05aca70862e82d70f94435816b0a16086488a85472231068629e913e832b090c23e871304ee532c2248194833f404c8109027203a408c3b78522833325bc393419583f20eca04dc09301362c0c331418f9a9e035463340a588a607ac38996c1046a08c409d8045014a270c395914d013d062e00391d28313461c8228211257906060bc854320b505e60b681770ab2150482941778aba156c273416d8b524b5c2af854925b10566b5985ee825b4aec95f859d216502b62d980ad0412085c8ad40ada042083480140a98126374c036408b8386033c0bf808b1aa202a46b7805b092a02b46b5812d194612dcb158d3f108e1c24b078d471acd04b60458d51154e016a056c05b011635440568aa7194502b60548d6f015a34fc25881c30e0e016c067817f0e0a07443a28c73060a05b4ae740ad80b602a46b7808b1aa2033c0bf842d2d8a328c25b87050816217c6398b1510ee073c41d95cf033e359a02dc1c3019e05fc02d808b1aa2073c4a38ca303a635ac38381d11a7e10e442f887b058a0f64341832b10ee1dd4367947a80b702a46b7805b19461c1425b80e901163544067817f038604b426b8c7309320fa447c893f015a02a46b7808b1aa2033c0bf84132c5634fa096c0a91ade1c1425b80cf02fe070c37886ed18e609ccae7405b81d2022c6a881590386022c6a893e718e61c34067817f059223b44ca960f1ace20bc181805b1ad65b1469f40a9815204b40744159960601b2096c1c31e8231cc38580cf02fe0b244768935025a34fc237882f2c1e359a096cfbd0386022c6a88f4118e63d5c42080cf02fe328c05480e9059223a449d8a59196634fa054c08b04523542045c08b0152340c0968c73019e05fc08d806d03860ad46598177194502a604581591ad604b46398241019e05fc08d806d038621fc26484870152210465982b51a7e328c21193ef1f3213ac1cf80e907024cbc0ca4177833234fa0acc08b038604b463987571946033c0bf811b00da32ccb568d3f0332340a096c1590492033c0e1812d01d2227c6b78cb3031205946b3412d82b2033c0bf811b00da070c0bb88e911da4c2c1b28179194604b469f81811f36108c6b38d6f033e08940c78d5c8303070cb3a815882f30564701808a82ef0564067817f0386494c98e816d832e06046b34159819e05fc0e18d6b02b2328c25487032b7a074c47b88d7048a0b24ae78d6701d2065c41d856082b3022c6b580cf02fe070c6598adf1a7e210425281d502b203a40adc6eb02ed056624280cf02fe070c6598d3f084635ac0ea81e71ace056434a8a9d1ab9056608d806d019e05fc211836119be12146b581d503ce359c41d867f1f25046e04581c30c22070c08d8a191acd046e0e1811b1e8231ca08dc0cf02fe046c65181c3196634fc0e88423090a36bc34d8bdf1ab9046e70180cf02fe070c6b58cb31a7e0754211811b1ace056415a8c73090e079a0acc0cf02fe35ac3478d3f03aa197208dc1c301ff1c2cb0740cf8386033cb1f80fe819f025406780e881ff354407f812d1a7d03fe0e1806d01fe35ac6a8811b19462884045411b8386025407496a118e61294375844b090a39a438181dd11ee573c46b8a03032e5ae45438cdf01960a5c6c394731ca503fe6a881c3012a03a42258f03113e03fc6b74095876a02540e18d5102b21c1cb1f87452c1e01b46398d67105e016c08d4159838635446b5815b1a7e58b421b8ca30e565904b1f840b0bee0de40ac806c82b735ac0ad8ca327ce31cc375848b047612f41d081c32c8258fc4ba969700da359c24b81a3105e337c069825311d223b4479893514160f3ca5483172932035a0adc1c308a21cacb20963f0bee0de403680b302b307ec639409581d204b469f841f0129046e08d8d3e825b070c659808a823707c40e180d990be028e1ec9616812b070cb1f8095016631ca04ac1c3012a58fc036845101461b240e180e9091a359c0d193f9105e444447688f300b624d45058d3f07a20c7cb15828b0fb6125c4108f6919bd025605180e90386354406c8cb31e8234fc639809507ee359a06cc08b1aa1028e22580cf01464782067c1c32d4231cc225969d092a58bc395963f1ade5a5c1bc8aa70bee01b425d8ca31a061c140ec8500814735440458d5103865a8463986eb0926112c6598d3f094a02546b380a309a2) (ReplayFast.packedGroup 6 0x17bc09481b5000e078c0ea8423111e4eec010c02d0289005e03c800d03d217bc43f8129036a001c0f184230182005c4ad930b124624ecade80c50486132c0878adf11ca1e9c1e681db06f6179a00bc0c1025206d400381e3001a07a40ea8079084602d40ed8de109360a5c414883b07be01ec0cb868f0dc60264b5a400d805a01b403c8487025206d400381e3084612942f7800d09a25ab41bc8377146a0304234846b016a076c45b8297266a4c0c07d94f6801b17bc388802d00da01e42438129036a001c0f18423094a256c4ae895f2616235c1b2809b018a074413281112d5a030443a839f1e06215c006807b263a06fc24e80170442065c7e681051125005e00381e30d360f6c0d8400d90ae20ec43b400b889203a2003c453002e024c036800707220302003c129036a008403c809300da005c1cb81db000e053c10a8eff018a002c0df802f007e022c06d81e8801708ec03e809300da005c0108397068e02c40ed82fd025206d403c84a50922001c1da8379029e081c10a800b004a0344474891924a62a1c01b80cd009a0a2c16f93b31ea607a40ee8e6911ee23ec2de88ab124e04741d283ef07da0d74006833301be0a944e68bb72061013609481b5092212941a382fd047603444749253032e0cbc17a87c3009900960ed808b043e0092026c129036a1bac11d82fd068e129424880d111d22804929819707ca20a441a88871eba0132068c129036a25341f6812280170bf409481b5094a124443f8cdb09a2046c4ad895d0c164c2c1fc88d7123639a40889253150e07a48b3800b024220b40cb80cb101a05d42c883e480fb00840948347029e27e443f809300da005c003839701620b1c03e81b5018a034473481e9037e0b4c9b282a903b60bf403c84a509220de406e88e9037604e409181b12a7e105a068c021029e21fc049806d002e001c05882c700fa06fc03c88f711ae037203ec1b3093a5a1c1ef8a1d045a0394078846900fa322a010c017012601b40038229029d005e049814f00da005c0748021099202c42e680808043590403c806d01c206fc01080b101c60bbc145801701d21a1c0ed80c105fa034408d814f025206d42c3860b026a02c417b87a30e2a0bbc14f95331aa605442f8812b026211cc0b14151900e04140348f032b660ff209ac06d2c8201e407081bf004202c407182ef0516005c074868703b6030417e80d10236182c2c3814f0e2a0a7ca9985ed0bd604ac0988807020a00ac03488350761038e036964100f203840df80e30162031400b80e9025206d40a785cd01ba23a49858e6903d228d4781810481bb04a49298a87032e032c1f881db01ba046c9b287150b0e182c42a86190bd9048e0608129036a4c2c49183f91cd20d740888a5103d1038e77f814e8043053c77f814f004213240719641018a005c0748129036a01e425280b1057a173447296ad011e0c240f495ab06e20774733884108050086b20802100f1038eb2084cf00f10086060837b0041038600b80e917c2368c017968700f6022c10f87f501e20e140d885170269005eb20814f1dfe031400b8129036a590403c841f238d005e00b81bf00f204a40da841f07420ed424384a50d52053c09481b522a6048c1328e69022207a442b8377146a07bc0f285df08d2117c23581bd01c6032407041239d4604a40da88f702a222ac06083110245005e03c8129076a053c12480170e22059403d8857112629cc4198426829f17bcb06809e804300840ed414588b601b2094c02302b1048e09481da823f034c0bf410182da05e40bb818120a103beb0781c681a7071c2934067861e03bc5ad80d318d5017e3cb9514808f026c02392272c2d011e04d804704de016eadd86bb2c61016631595ba808f011c2b980470e26019c2fa404fa70e017c0698c64808f026c194809b008e0ce459e8145014a048c02780590136043c19c818280b34f9c24a8497038e047c3fa810b00b641ac077805880b7042c0838b5b20e1013eb62800f04f205549bb809b008e1c4c19c814508c60294091817f00b64f9c24a8497038e1fd4779804f2722021c024852709aa0bca027c7f5038e05fc02794cb009a1f1c2088416809f532c7c581990eea21b4080804e80b7003c0aa809b008e1c4c13b95470ba60ce459e8145014a048c0bf81611c3a42f402495352996016c0a7883f094253b43ba81a3009e0b9c080c1010432142a0a7c4630b22126c7d7405b814a026c09182792d8a0ce470e800f217a54d4024817f00b621f402784490111016e024817f05d60bb41fd814f04d6016c8e491cf0a76472a0b0c00f01361c4c19c8b3d028a0294091817f0cc206643ab816102e621bc293805102d6071a0b9c17f082e4e440298515065e06320b0c86b10da149c029841682ab15940b94145808e119c04d8243035e551c2e9946082772a2402995dc808f026c0239546811303a40ce8088809f013c89e91450aa6450a077d38716b5013e02791470a764502027c5470341011e04d810f035a183430895e103ee07cc0fc804f08f211c409180a50e26090c330813b028a01bc2e98155035e0664518804702c203bc0bf852710da21bc20b939107aa06360e0819e82c34e340c140ef838e1124987886b0985011e70e90bd008e0f549c68183008e058417582ed05fe170c07791ce82c30124285816101de)))) (q (q (ReplayFast.packedGroup 6 0x155c010414f8aa600820a4c5fb004105162a880208287153c010413f8ab6008209cc695004104d634680208267152c01041318a920082095c547004104a62a180208247150401041218a7e008208ec53d0041046e29d8020822714e401041118a420082083c55f0041040e2ae802082031564010403f829200fa07dc1690c59017e032805e81ef43bc1e340f38eee04fa078c05301db026428c40e580ca017c48889e306b21e5c40040458de254d4022932881c71ddc2c740e19902516206fc54d004103767ba800680f701ec0c440db8a060bba06bc69b004103465028d0e819f58c400340cd8d92001a062c143077503063838198811b023401040378fea00dc053908e807f03dc9c38cb6807700ec01f40a9846e149c0bf40299bea02a401440bda772064a017c22f005d01ee03d821b0b6102d60818583004102a61058213041e3ffa04dc59f186501ee82a82132019001600293912b3e16b43eb40678b0204040104055825a42bc2cd90b0806b105c010402589ea008602a8035004a06c40118c6f0042019c92c8dd11a31019e01a81b12c7e2f92010c021004a008c1648c6e806b00d4012802318de008465e8d5e806b18f411481b12cea06c437684951076111443e88770f4221a41d5882307c23744a2e4025804200d468e81b111d24c2c012806700f50096012807b006a03a203dcaa7193d0096474930b0c8e29340128d3b1f363592012c43910be21ec012930505a62a3a012c85f149a06c401a88e92616347c1f481cf058a009201ac8e9261606c401a807b00423584033ce6915da019a010c021185901ee0d8802100f605fc60780958dde334a03dcc9f11da26540d88975006a35841818d5e80cf34ec6598d64806b00d469d81b1004631bc1da8021149a019c0bf819d084201ec64f8975038e096a03dc8ed126a008c637846f1052122c21083a111d224ec98592fb047607442578a591f3621d41ff845d04ca210467f82a905f60444439887709760ba41b74067ac2206c201ac1b100460ed4010843910be21ecb0b967528661bbc175811e804b1c1c21c885f0d060cac1ec86cf00cd0086b208451040e008c010887d05d61f1c11b839b072a0b7c04c858f004a042c842908b20fa424402082228043008443580012c821144011839b072a0bac1698099046e009408581df2106422c7ee907f210a00d47284021800e5904228839b072a035c04c802105ba17e2010c07b000e1144103802318de0084012810b2c624234841907d0dae48ac3fa824d211e23bc72b8107123a025418c8cd681333744003407bac82114403d94432bd501ee0038dd108a25904003969d106a18f403d8d651a762a9cb4884bb1ac2211c00081c510d6024c43487ad1efa12542348a61004658c4a9f8511244e018c99b800b072a009483f908b20e627ec8434093ac7e001a03dc4952d2211a4530863d1a7612ec23580070e56590422886610e0e585c35d86bd0dde1704a9f807b033221ec3d185d70b221f641ca87f480f70ed4103886b00f647848f191db236607d43b189ab2ba901ee010807b0856252c90289ab13a207d48dd90e723e101ee90991bd03ea0fcc4d2915d27b653bc94f920080ab00846a64023ac66001a010c89f1aca001c07f807b000e05bc67e80211ac2380c7a08022804305bc0038f4102de357c03d8cfd000e32cc69d8c6f090a01540108c2c811f1844003407d817a0f9203dd36702dd01e66e8817e80cf21dc272887a80bb0b7caf5405583aa108c0f3404d8d7657fa01fcbbb270e316a01dc4e917a500de27d864f179900be056817e805b1b14393402580ce2292011ccb31a76129c1a3870b18de121cb04802102fe008c211802506f20dec64f8cd703a20d2c1cf83a10356112414b849b1bc222dc1ef883b0a12065c6af80f3043a0914aca80851ac21704b2f4025804258240bf8cb30e16583c69d8423099a0692011ccb31a7658240bf842318de129c38589d70226583c6af402194423d04b048c6f094e58fc0678c9f00da3bdc08c88e9261639fc13284650029005e3339206801b1464b1b85168017420c8f191e123ce479401d91da800f008c2f7800726ce0302003c079000e031400685ee800f002c2408129036a129400381e308420e84076400d801a04a40da8079094a002c00381e3002e0dfc036866315be07a402a884103aa056c0df401780f2003404d809f025206d4252800b000e078c02a8285037d003609481b500f2129400583b5000e078c0ed837b02a6031400685ef012601b43318285037e525c6e0805d0265003603c81db06f6002c1da809300da087c3fa818a801703a405480e9001601e400681e90bde04a40da800703c607542118017073e11a40178025010220e401080c503fe4fbc8c68841110a06448c5402183b604a40da800703c607a40ea8423094a1c6456f88410802008449f80c112be02d2012c129036a001c0f18079084600340f485ef002e0e7c234802f004a00b2017c129036a043c44a8287018900b6016806d072e11c456786ad29ed0096016806d072e20e4535887c802f17bc00b84c911ca00bc04788b7004900be03c800d03d217bc09481b5000e078c0ea8423021e4eea012c079001a07a42f780170992239409481b5000e078c0ea8423011e20e40128adf032207fc8c588852319009603c800d03d2) (q (ReplayFast.packedGroup 6 0x175c298830b037201ca005c0b1016e027c05080ab03c200ac1d480590bae042c3fa817d001600ec036804f083e0432010c0b703e202c410a9641072a04dc10181e5007e17640108037023201b2060c02b03960c2c2c8403f816e0592010d0cd21a6053c86a401f80420bacb2082d905da0b940c480b1003e47748e391b3233a175c2ec81d70b86479c11690ca803f008416c82eb031202dc00f81d72c82051410181e50f6e088200fc02105d6590416c82e5031217dc05b80b1010a02cc0a2820303ca03440608a1111aa01b40cd919b23624da48ea8167003e017c114803e8183080c0f2814500420bacb2080b7033603440c4802105d6590406e91cb0bb20302068c20303ca051401082eb2c82062405b80b10bae472c0d6806c818302dc10181e5014a051404f80f705b20b941758207244e2814060884110d619f40e280d10e0a22340cd919b2362475c8a883c32791066e26782208183080c0f281450162028c000822700da034444591d5223a485c31b823a80430bac06e82d905da062404f802110d603042eb85d903ae476c8fb819d000228140cd4021810a02dc3da81890bee00844be88d705d6590417680b10166080c43b86d703ca47b433e8231032e1d4c0368c69009a09320cec19d23690906120811b029e4512120d141025644f211ec89f1ae906b60d6823b9a0a0dfc110422f816201b2116c05f04530c3cb2342258dca18ec322421f8c46087a111c0df254d08866aa81ad804a022a003c1ad000d0036006800680b7016c00340a38146001a025c04b000d056e0ad800682c30584003416382c6001a10fc335000d025604a8006808b0114003402d805a001a10ec6c1000d0306060800681df03bc00341af835e001a10bcbdf000d01ae035800682bf057c00342158e8a001a109ca9d000d084677e8006841f1934003420d9efe001a105c757000d08265448006840b25d40034203ac2e001a100d60f000d07eeb35800683f34e9c00341f7a79e001a0fad457000d07ce9c0800683e31c1c00341ed8dda001a0f5c70d000d07a6306800683cf1c9c00341e58dde001a0f1c13f25c5077600386bf0d8e1c9a0edc5cf296d076633e803483af175c57a41d5800e592c05941c9a3c2454c33391dc838b03ac64e40358afe00d20e1d5c5000d0706a3a800f2b2506fe7a2800682f74d6c0abc15718d1030e0bd837f018505ee9ad8c6881b30524036409f813e07c406c409f82f6027a0dec439092a20ec1d3930510fa0b7c1f041ad80e206b20ddd135023644ca06fc1bb01be053c95141bba512040494641b58f6e49e2001c003207506ce00c948d03f906c6098812b0236405c8e88d97239106b637680b90b0a2aea0d5d07b2176084c85941498292022a0d2cdad01d1068e8fa811b2405068686681531fe505d617582d908c6117c1b885dd02e9067e22f962281db03b481091f1024247fa076c0ed02a604c48f6419d87ea00020ccd27724f2046c93e419182ea4d420c7c1030136021c9714145acea001a07fc0ff000d04b675a8ea902a604ea04dc145027e4b4202ac12d013601520c6ccd10fce022a0c5d0210256407209dd023027640820c4c72b000d060601291f082fb422c842814f211904a642f8e6e823b047409491f302264802094c143025247b20bbc6f1000d04768fe91ef023a483203cc079000d05662f494ef139d05560ac8155023a053c94c417588be53620b9c08d0299058e43e931101c62a220a6c0d7004a412209dc14f2035048e7f28fe702363faa076d01d0236406a025c04b1ba25042047c0252109013606a808a8007048c3d1804d0bb2000c6c995b30bae0dcc0478ff5207e40b48038359027603b40eb413b8c220054076c66910de410a047c15328ea003c3d195b310de001c2eb85d9183e1844ab882510029000e091804d0bb2000c8cd85d702ea054c0478871000e2a2460f813b2b25023e2eb85d90cc209fc4378871000e307c0439291251e4a5494987cd11161dac3c9827a809b01343bb8123011e51d400780ec811f013400394610e0e54b4043404d809a04fc06f9034809b40e40a992888007466c091808f0f4621bc0a690392086037c81a8177298a1dcc06387db000601320a6c773018e1f6c00187a3027e054c9529289298a0534026c163000e51840268707080a47020b1c16319ee05f4601414d8cc219a4ad99180811f1e8c16b845310de21c40b98153029a51d4047800f03020afc94a414d829a060e3048006829b054c8e4814d01c65774003408f811e00520c0c661027219a4ad9817f0b6a45fa0b9c7a3208605cc0bbc6610cd256cc8034173800e18248208819000e17640bf80d7007a3ff40718611000e40b47fa80150bae0374544903f06e60d644458d06824705cc0bb8131023640d409182bf00a6053443881798ac2001a0bbc173026205d681e8871110a41020b9c123206e054c9438175057e16d40299135042e05ca0bad29d10e220c2091c123207204c494b4123824604fc81b417388a605fa0b7c709000d05b62ce85a120b105ae2cd8fe482d318d42864037821600da00bd219002e45820b2c1652402484c08d91f2801b0124006416582ca04ac0a791ec82cb47fc08e91f082c3012428b815b8dda1f3a016c6bd00590566946929b02364a9a0aad28b02564a1a010c5630041054e2aa802082a3) (ReplayFast.packedGroup 6 0x7c01d81610d76033a00fc05d02aa175c2ec800d00ba055403087891b26106c04980150076081c00b822b0a22019400f928b25521d8c018401f805a053c00f4031a4ca4aac8798c7f255e039414087cd108600c2032d28d256643d495a926724fe4ac41fa828100ca0d6415b890f1222278c3b487cd069e210c402401fa51a498c948929507ea03e2006c05d0076007c006851f02a90176049805d002a026400f851f00fa47342bb80e280fb17dc0c4405d821a473c05b86612b0a114c01d8005026a01749438665252a21ac0bc87531aa9017605b811b0cc2561401d81bb08a6066410382e523360f0447f8907240a06d4215404ba5424a24951927b024e44da01dc227002d00b693b927f024a44c2010d44f217d005e0c481e90312060c0c4802d0042005c0b782011cc60594030841b030a0b9c43d40178312024c0b781e71b2e00b4ac280150166008410380c510d61f1c43782e505b205d400b81c92b120f0c01d9227012253dc412933b07c2042c72b81a3182d00ee01695850126005417295890392005c1e182d91b2e02cc0108207017e01f41d18c170142395c0d140218126008201cce6302c90086010802d803e080c28f82388043008421d8231002a02dc01d841b005a0054010843b016e00ec20d81c904620fac05580b3040e1f1c43582e505b2005cac4815d02de026407895f90402010401c81cb291a4212010c01508a6008401dc87b2b0a0312010c099004100b60b281df10f90086002801508a602dc20d81c9016608c401083e30b1e05943d0886b05d60b94434801701c65624b0085c307860692010c1fb004203fc42781e50836398c0b287c7010201a4082845f039a489c02580a08043062476085d7018900160c481e9004202640024021ac820bac010402ba70e022a002c021000a11340158165083621ea015c16f004208047314021842e0264010845110f621f411b82350f3e53bc01a4021804200ac10b80ec805706242b8845101320072010c0210ad60622010c7a3000a56cc35b40059b0a008410b814508a20624b208203007607940a882eb013600ac01685d70bb219f443b963d05a604dc2708005014e03f408c81a0805b0084b2082eb042e0514228803b01d900aeb48846b0752080c35d818901ea00b40df964108a200840a28237035206dc02e886b0056175c895402b90d644ac2ec87a3019233540604021805636140c48099028a113443e852f004100ae2288235046e0264015821710f642fc0ec402b846a07bc0ee81f103da188c01580ba80e701cc8119213026248020a8c09300d9050e044906a824712e498441098126042426f82d3028504262c987c7021205fc0a884de8213164c11a8237019e00749138109024658f49c34151872a051e2c9809302164e1c7f58fe3024608642c78fda8287164c2ec8395026e042c9c38fdf1fb20d647f7413f86fe343a08ac1772705040e02c8e628203129439e40e3a39606c48e740c78b3e05aa01fc099007e398a054c0971a86074465440a380f2074c0e2405f838e4ff424a8f96806f211c44f8d328067060c0bf4005800a4852013c201006e079a002c005204a04c4901401d81c602a2002c005204a054c90a40058132001400e8fbb1ede1ddc063401d800a3af400e85cf23ea009c01981af010e00f443940339d7a009c9c885d90bae364c15181c10066017a04dc23510de028a00ec101003a026c9644101803a001475e8101020606bc04392e1027e063a080c01d000a0404081c1c10205017e92d910125d249d4975914b00be4c6c1ba41018d7a00740028ebd0202040e0f192e08203021c07181a6803b001475e904d20be36c43bb80990a2a14640f6800f28ea48dc2e781f6800b3af4002904d1b6241740809059003a41840c18027832605bc2e793b8803b41740809059012636c475e801d24421754a77901103064e4481585cf007a0a8ca278015200204e4013403d8306173ca7781af217e00ba00ed05d0202416440c818320ba040482c8db11d7a4e44815801d0c6200f4800803382de173ca27401da72240ac82e90bf200218e401e4005a3ea001408181071d7a3eb496f801d0b9e060c0d790bf0b8900767d68ebd02de173c0c182a3289e1712002c103020e024c96f80051b2649c42ec81830bae43f49c892e5016649546ed890f122a4e3c01988c312923c34187810b21750016083810325be3eb475e81f1000a07b43118146800b07c475e800524aa045485d85d90306057c87e819322923c3400e92e6827b060c28b413b811a01b2086c0991b2d03de5ce808a81e7088c0a1928a81b7035c12b4051ab76537cb2295952752014406d40d18a2a163c28c802f0152051421e8aba808b0edc7148013008902c66408bb081431fd417282eb05fd027e09d809f020e05448f8409fa426054c8f940738316041c09991fe80b307c40f68584807f07b40fb403baa6e03cc0298236806f079428a401f803e02dc0558099028a145a00fc0a50017026411780b10312007c00580b3028a008422980dd016e027c43e887b105205942ec867d006e022c1108025047900de0459155219a476c0e28119006e1d4c1688389236a0fcc679403798d233e406a83890602075c9b7817b05961f6c0cf402b848e0d12005c0b101661fd405880b70042114c04f810b001604f41ce85c302aa))) (q (ReplayFast.packedGroup 6 0x55c01c804b009a121402d400780d6132c003826880d709e4035806f802a02640458005040a085c004806d800604d40c0406b8132022c1058005014a03740a0807902ae015424288d712ba00e40808f728073227c01c403d82de00f2018c0930061019e061815080cb024c27c406382920542015c02b02a10186046815080bf024ca70405da70e054202dc14b02a101661a8815080af024ca4640158126005200cc0930031015677b81508023024c00840538126018a028c0930f31013e0499336809b03540a840498126042a023c16702a100fe0b785f4807304fc0a84037859a067a01ac1cf002500cea4f810f0bba0622015c04d02ad009e0f68162804307b409740178126013c0364005800a001e10b8000800b05bc100821702de024c0418215000a005c0138031038e4ea402e8495154e024c003800526ea1f0c9a88021002a14d409c8097012100860b78093000e00149ba87c7042a008404c80d90116054403d808d0bae0422010c16f000e00149ba821500a20e5404c816f042a022c0108150804f005c041874d0a4d007e20d8164802f02640048165012605bc43d8215000a026400b803129de516c04140178012027a003c00500f205bc003885f10ee538c27b801703da07d405786230422076c04c85d70fea27da00bc017000e217c43d82eb05b2048a00bc16f000a0854003801f01a5001e04c800702de024c10a94e30215001ea71816f0126009c00380832d6608540158197002a1fd400b81ab00da039c04e80a715da23dc46b9281011500ae0b78027000e020c10a8093002a1fd400b8117014e074c83c9069043241da00bc093002d009e0b78093010612e410a8005119e02541028aa709b6047c077849701f6050c00bc02b00d9001e0038016804302340a34007813207a410981c3006607e410786bf004e0084a7b8006804f001403f84b92d665614a7180271c9e554c156943f09d900ce049800500ee07f43cc88ad002e0e3c17887c905724d4c7274007812605bc10a80050366320404180210a3a022c5ce80550436001a00bc093000a02c400b4027871e0ae40c840178106005c293402189721f1c43e887b0f02103c01a80b503d243fa00bc16f000a320410a80e1037a4f12009c017046900260008087032621f2003d51b018e3fb40b6904c80030004013800700ce00fc08e4007804e0004003803708a60b9c227844900660024049803708a6001c0198139002a01640c18e62801305540498139002a016406b8d550012075401880890481001e013800100e6024c0008027000e114c0098061009202e4038805b00a5004e10680930041001e04980270002001c00984530043589c02481648027060c0008027000e114c02381eb00fa019401a85d30042009c000803500ca01f40038453008e07ac2e980bd0072004c28b862702b500e60008027000e114c02385dd021e00d402b851510e600e4206802e80af00d4037851301a1011e049807d00ca00d4008879902de060c2e9851703da48dca27836b005d001e0038036807350fc02383e2800f024c01c80270002114c17082e7089210f416a8c7f02de060c0bf85d100da03a402b81650092398c08194bd0172001c00a8781287e3ae443f8097289e16ba01cc033004e000401b82e105ce10f401c8061121601ac2db805f063a32ea035c093040e012408185190f0221cc0fd83e280c3009c0008164807307b40f2803880bf16d42bd4037804e00040394027800200dc04f8027000205bc224806108361d2c39f8873007b080441f4037806e060c013816f04020a8a01bc4530132024c01b802702fe005409c80d90276415201bc093004e114c147807500c242f40f9801502fe144409c80f6804f062410e809308a6060c01b8103004e077401e40378126009c33b886d08a6060c0bf85cf0a66112422780dd03e208240228aab29c204540448dd90005009e0f88215004e0004439853103061124229844f006e017c3c080d080bf060c0bf80dd043e0116049806d011605cc001403783be071c09681ed0afa02ba013c00110e6114c0c185330892113c17382e115560b540eb809329c2016402284e1067e170c045806d00960652001c1871ae90006229815101261f1c21e844f05da21bc013801502de02640bf8001011a000c100808b0272023428a9049029a08ec01b806b1ae9009e0f887c708920bb4438805f011a009c10481e702ee03bc0448ffa80bf017c0bf400385d20b8c001402783e2009a041c00500f100ce2298032808301040b282ed0e99010603c80930162059416c82e505da005409c80832d66028c1f584192322463c8c4916f22f621ac02094a316aa465a041c093002a04e40b282d905ca0bac0ff80a92322463c8c1916f22f6044c08880410ee2464c04d890f271e1ecc92e8083232a41e418785bb11d5026e0498dcb047e0d1c23b4091a322403c090918e80fb3eac6d481331f05019603e8065025604cc6d3407d9f5236ac0988f8480cb3e040838d9e80a705940668033027a01240298c810159017e0f2820280bb567c0ef805e8097022403c4031a7525382016c0d7222d007e98284b902e20b4c094400d816e00342fb805d007e17dc06f80f2801b02dc006818308a6017401d803f00950036229805d0076003400f92a12546012c09580490a324a5c39f8060803f) (q (ReplayFast.packedGroup 5 0x40318009000a0174006800f008e023c005400f804601242dc400d800e0264011800500ba0024024908502a6422a005c8d311ae015463a40058132022a001c217000a000c00a80990012008c0458049002e355409a80252169000e00280dd042e02640048023002e012404587f5000600940c690b6800f026400280070016090c1058217001a003c0528011001235540bf80d7011600ac022802500ca42d2008c00101320084013400f819a02640048005002a0034036808a801b000404c810f15be213c08281590f8e2b2400481648017085c04c8001001621ec3e3800d297a0072006c007001a03b4005800f00223b02007c00b000a07140038023019a003c008c5d70311003e04c800110f6022c0028003004a21dc6ad8063001e176412e400f811620a40ab802b1ab605ec02c8cf90fb60e249b9803706e50036005800110f60bac0058011000a0714007800d0132022c000887b05ca0b6419f804303aa055c00c8057017e3a241b78cf900b2356a006c00b0022000443b882910f61f1c04c9601001a126c01e400d81320b6417587c729ee1f6c002800d0141003e008800110ee20a443d8099000a117c00780130fb6028419b82d9001b008c0658065017e00341b980668027000443d82e505d6067a008c00110f60264b588ec1001f0b9422f846b1dc22f9a005c0990046003c008800b01ba4d9c427841b003e1f1c0348081020a16340e6845f007e013c050400b81320044000801b005221ac0b280130a3e01d4005805f28b605fa014c0050002009c0018029006205a2014c03b02d1006e0028011083601040b2803b10d6196c0b48002802753bc0b240118002002456494bc801f026400780cd0011003e076800f019e001404c94ef000207b4022801300f1003e01180cd001d001e0038023013200b406680112d623b0422f846b042e0004004887b1dc206242eb80ed05ca2f9a008c217005a0334007884f26ce5acc06e8099000200240b287c710d60204034810508d2117c2c681cd007e37840298051009e00440e580a1046600a403c400f90aa037404c821700020024a7785350836006c007809f0f8e21ac04084691bc2072c017402d819a085c04c8033005a018c000800501d6022c0ab800309521ba40268055004a23a4477930b130a168c358803504cd00b60028079038e000c025802c8067018c000800501d6022c0ab800309521ba40268055004a23a4477930b11aa26142d285a30d621acc13381cf0066036c03c40338fb6126c21a8039008e02141198197110a0892003c099041609e40038033019a018410b805a80c30294037405b800a01e4045806100c6) (ReplayFast.packedGroup 0 0x668217000e026401180490006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41064 : (runProg 6 (evenMask 217) (s41064,get4 s41064 0) p41064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2809 u56 56),Z6759,(R u1 Z3 1)⟩,⟨Z562,Z3873,(R (R Z7455 u16 16) u80 80),Z562⟩,⟨Z1383,(R (R Z4885 u56 56) u120 120),Z1383,Z1383⟩,⟨(R (R Z2051 u39 39) u56 56),Z6118,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u109 (R u93 Z3150 93) 109),(R (R Z6934 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4144,Z7638,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2237 u108 108),Z6264,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z292,Z3488,Z7158,Z292⟩,⟨(R u93 Z1070 93),(R (R Z4406 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z5553,Z1737,Z1737⟩,⟨(R u45 Z2394 45),(R Z6424 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3672,Z7335,(R Z404 u80 80)⟩,⟨Z1215,Z4670,Z1215,Z1215⟩,⟨(R Z1869 u108 108),Z5958,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2556 113),(R Z6574 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2928 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R Z588 u16 16),Z3990,(R (R Z7481 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1416,(R (R Z4975 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2090 45),Z6152,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R u84 Z175 84),(R u64 (R u62 Z3280 62) 64),Z6954,(R u84 Z175 84)⟩,⟨(R u84 Z925 84),Z4198,(R Z7660 u108 108),(R u84 Z925 84)⟩,⟨(R Z1552 u126 126),Z5279,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2266 u60 60),(R (R Z6304 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z322 u39 39),Z3534,(R (R Z7200 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1114,Z4467,Z1114,Z1114⟩,⟨Z1773,Z5618,Z1773,Z1773⟩,⟨(R Z2457 u16 16),Z6462,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z475,Z3719,(R (R Z7402 u16 16) u80 80),Z475⟩,⟨(R u29 Z1255 29),Z4734,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6614,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,Z6826,(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4035 u56 56) u120 120),(R Z7515 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),(R (R Z5069 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2158,Z6190,Z2158,Z2158⟩⟩,⟨⟨(R u65 Z226 65),Z3355,Z7054,(R u65 Z226 65)⟩,⟨(R u84 Z972 84),Z4235,(R Z7713 u108 108),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3577,Z7251,(R u103 Z344 103)⟩,⟨Z1145,Z4519,Z1145,Z1145⟩,⟨Z1823,(R (R Z5689 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6500,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z504,Z3763,(R (R Z7419 u16 16) u80 80),Z504⟩,⟨Z1321,Z4761,Z1321,Z1321⟩,⟨Z1970,Z6036,Z1970,Z1970⟩,⟨(R u124 Z2662 124),Z6662,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3037,Z6875,(R u1 Z92 1)⟩,⟨Z722,Z4094,Z7567,Z722⟩,⟨(R u93 Z1485 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2189,(R (R Z6234 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z269,Z3427,Z7084,Z269⟩,⟨(R u84 Z1029 84),Z4342,Z7803,(R u84 Z1029 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5490 u56 56) u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2334 45),Z6380,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3618,(R (R Z7304 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1173,(R (R Z4575 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1840,(R (R Z5775 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z539,Z3818,(R (R (R Z7437 u16 16) u80 80) u108 108),Z539⟩,⟨Z1355,Z4820,Z1355,Z1355⟩,⟨(R u103 Z2016 103),Z6078,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2751 62),Z6719,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2828,Z6768,(R u1 Z10 1)⟩,⟨Z567,Z3877,(R (R Z7459 u16 16) u80 80),Z567⟩,⟨Z1394,Z4906,Z1394,Z1394⟩,⟨(R u103 Z2058 103),Z6128,(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨Z148,Z3211,(R (R Z6938 u16 16) u80 80),Z148⟩,⟨(R u113 (R u65 Z876 65) 113),Z4154,Z7644,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩⟩,⟨⟨Z296,Z3495,(R Z7181 u108 108),Z296⟩,⟨(R u93 Z1083 93),Z4426,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1753,Z5572,Z1753,Z1753⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6432,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z429,Z3679,(R Z7346 u108 108),Z429⟩,⟨(R u84 Z1228 84),(R (R Z4679 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z1905 109),(R (R Z5970 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6582,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2946,(R (R Z6791 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z594,Z3996,Z7491,Z594⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5008 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2121 109),Z6160,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3320,Z6971,(R u84 Z179 84)⟩,⟨Z936,Z4207,(R Z7668 u108 108),Z936⟩,⟨(R u29 Z1556 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z329,Z3542,(R Z7208 u108 108),Z329⟩,⟨Z1119,Z4486,Z1119,Z1119⟩,⟨Z1789,(R (R Z5639 u56 56) u120 120),Z1789,Z1789⟩,⟨(R (R Z2485 u80 80) u128 128),Z6470,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z488,Z3729,(R (R Z7406 u16 16) u80 80),Z488⟩,⟨(R u93 Z1286 93),Z4739,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,(R Z6004 u108 108),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R Z6630 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3020 u60 60),(R Z6841 u108 108),(R u65 Z65 65)⟩,⟨Z671,Z4050,Z7522,Z671⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5091,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2171,Z6200,Z2171,Z2171⟩⟩,⟨⟨Z244,Z3375,(R (R Z7070 u16 16) u80 80),Z244⟩,⟨(R u84 Z1017 84),Z4250,Z7743,(R u84 Z1017 84)⟩,⟨(R u93 Z1594 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2321 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z353,Z3585,(R Z7273 u108 108),Z353⟩,⟨Z1149,Z4535,Z1149,Z1149⟩,⟨Z1827,(R (R Z5704 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R Z6508 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z509,Z3773,(R (R Z7424 u16 16) u80 80),Z509⟩,⟨Z1327,Z4773,Z1327,Z1327⟩,⟨Z1974,Z6046,Z1974,Z1974⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6674,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3051,Z6901,(R u1 Z102 1)⟩,⟨(R Z748 u16 16),(R (R Z4108 u56 56) u120 120),Z7576,(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2199,Z6242,Z2199,Z2199⟩⟩,⟨⟨Z277,Z3451,Z7089,Z277⟩,⟨(R u84 Z1033 84),(R (R Z4356 u56 56) u120 120),Z7833,(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2338 45),Z6394,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z380,Z3635,Z7309,Z380⟩,⟨Z1184,Z4588,Z1184,Z1184⟩,⟨Z1848,Z5801,Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6546,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z544,Z3825,(R (R Z7441 u16 16) u80 80),Z544⟩,⟨Z1359,Z4831,Z1359,Z1359⟩,⟨(R u103 Z2022 103),Z6088,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2757 u56 56),Z6723,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u103 Z2832 103),Z6774,(R u65 Z20 65)⟩,⟨Z574,Z3884,(R (R Z7466 u16 16) u80 80),Z574⟩,⟨Z1406,Z4932,Z1406,Z1406⟩,⟨(R u103 Z2065 103),Z6136,(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z163,Z3255,(R (R Z6943 u16 16) u80 80),Z163⟩,⟨(R Z905 u20 20),Z4163,Z7648,(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5231 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2247,Z6284,Z2247,Z2247⟩⟩,⟨⟨Z300,Z3501,(R (R Z7191 u16 16) u80 80),Z300⟩,⟨Z1096,Z4434,Z1096,Z1096⟩,⟨Z1757,(R (R Z5594 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,(R Z7363 u108 108),(R u65 Z446 65)⟩,⟨(R u84 Z1233 84),(R (R Z4695 u56 56) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z1917 109),Z5980,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2970 u60 60),Z6812,(R u1 Z37 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4010,Z7502,(R (R Z614 u80 80) u108 108)⟩,⟨Z1442,(R (R Z5038 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2136,Z6172,Z2136,Z2136⟩⟩,⟨⟨(R u84 Z184 84),Z3328,Z6984,(R u84 Z184 84)⟩,⟨(R Z958 u20 20),Z4215,Z7673,(R Z958 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2303 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3550,Z7227,(R u103 Z333 103)⟩,⟨Z1133,Z4492,Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z5654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2491 49),Z6478,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z496,Z3737,(R (R Z7411 u16 16) u80 80),Z496⟩,⟨(R u93 Z1299 93),Z4745,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z6640 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3028 124),(R Z6849 u108 108),(R u65 Z69 65)⟩,⟨(R Z695 u16 16),Z4070,Z7533,(R Z695 u16 16)⟩,⟨(R u124 Z1458 124),(R (R Z5098 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2181,(R Z6208 u108 108),Z2181,Z2181⟩⟩,⟨⟨Z259,Z3392,(R (R Z7074 u16 16) u80 80),Z259⟩,⟨(R u84 Z1021 84),Z4318,(R Z7749 u108 108),(R u84 Z1021 84)⟩,⟨(R Z1627 u16 16),(R (R Z5460 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2325 109),Z6354,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z359,Z3593,(R (R Z7295 u16 16) u80 80),Z359⟩,⟨Z1158,Z4550,Z1158,Z1158⟩,⟨Z1831,(R (R Z5721 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z518,Z3797,(R (R Z7428 u16 16) u80 80),Z518⟩,⟨Z1333,Z4799,Z1333,Z1333⟩,⟨(R u103 Z2006 103),Z6058,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2708 113),Z6690,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3093 124),Z6912,(R u65 Z116 65)⟩,⟨Z768,Z4123,(R Z7613 u108 108),Z768⟩,⟨(R u93 Z1493 93),Z5159,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2212,Z6249,Z2212,Z2212⟩⟩,⟨⟨Z284,Z3456,Z7110,Z284⟩,⟨(R u84 Z1037 84),Z4382,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),Z6408,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z386,Z3644,Z7314,Z386⟩,⟨Z1196,(R (R Z4606 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1856,(R (R Z5839 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z548,Z3847,(R (R (R Z7446 u16 16) u80 80) u108 108),Z548⟩,⟨Z1365,(R (R Z4845 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u103 Z2027 103),Z6096,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6729,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2895 49),(R (R Z6782 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z581,Z3974,(R (R (R Z7471 u16 16) u80 80) u108 108),Z581⟩,⟨Z1410,Z4957,Z1410,Z1410⟩,⟨(R Z2082 u120 120),(R Z6144 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3261 u128 128),Z6949,(R Z167 u20 20)⟩,⟨(R u84 Z921 84),Z4186,(R Z7653 u108 108),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),Z5249,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2255,(R (R Z6298 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z308,Z3527,(R (R Z7196 u16 16) u80 80),Z308⟩,⟨Z1107,(R (R Z4454 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨(R u109 Z2424 109),Z6454,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z460,Z3713,(R (R Z7398 u16 16) u80 80),Z460⟩,⟨Z1241,(R (R Z4718 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1934,Z5988,Z1934,Z1934⟩,⟨(R u49 Z2589 49),(R Z6604 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z2987 124),Z6821,(R u1 Z41 1)⟩,⟨Z618,Z4023,Z7509,Z618⟩,⟨(R u124 Z1446 124),(R (R Z5053 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2152,Z6182,Z2152,Z2152⟩⟩,⟨⟨Z189,Z3339,(R Z7009 u108 108),Z189⟩,⟨(R u84 Z967 84),Z4227,(R Z7690 u108 108),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2313 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z340,Z3570,(R Z7231 u108 108),Z340⟩,⟨Z1140,Z4511,Z1140,Z1140⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨(R u49 Z2497 49),Z6488,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z500,Z3758,(R (R Z7415 u16 16) u80 80),Z500⟩,⟨Z1310,Z4754,Z1310,Z1310⟩,⟨Z1964,Z6022,Z1964,Z1964⟩,⟨(R (R Z2651 u20 20) u56 56),Z6654,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3032 124),Z6858,Z88⟩,⟨(R Z718 u80 80),Z4078,(R Z7550 u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5117,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2185 u108 108),Z6218,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z265,Z3399,(R (R Z7078 u16 16) u80 80),Z265⟩,⟨(R u84 Z1025 84),Z4330,Z7770,(R u84 Z1025 84)⟩,⟨(R Z1654 u128 128),Z5472,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z366,Z3613,(R (R Z7299 u16 16) u80 80),Z366⟩,⟨Z1167,Z4556,Z1167,Z1167⟩,⟨Z1835,(R (R Z5743 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6526,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z525,Z3810,(R (R Z7432 u16 16) u80 80),Z525⟩,⟨Z1349,(R (R Z4809 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u103 Z2010 103),Z6068,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2731,Z6713,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 (R Z3102 u108 108) 124),(R Z6925 u108 108),(R u65 Z126 65)⟩,⟨(R Z774 u80 80),Z4136,Z7634,(R Z774 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2230,Z6256,Z2230,Z2230⟩⟩,⟨⟨Z288,Z3463,(R Z7130 u108 108),Z288⟩,⟨(R u84 Z1041 84),Z4394,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1733,(R (R Z5538 u56 56) u120 120),Z1733,Z1733⟩,⟨(R Z2381 u126 126),Z6416,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z3651,Z7323,(R Z400 u80 80)⟩,⟨Z1201,Z4619,Z1201,Z1201⟩,⟨(R Z1865 u108 108),(R (R Z5859 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z557,Z3855,(R (R Z7450 u16 16) u80 80),Z557⟩,⟨Z1374,Z4862,Z1374,Z1374⟩,⟨Z2041,Z6108,Z2041,Z2041⟩,⟨(R (R Z2786 u120 120) u126 126),Z6748,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2810 u39 39) u56 56),(R (R Z6764 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z563,Z3874,(R (R Z7456 u16 16) u80 80),Z563⟩,⟨Z1384,(R (R Z4890 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2053 u39 39) u56 56),Z6120,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩⟩,⟨⟨Z139,(R u109 (R u93 Z3151 93) 109),(R (R Z6935 u16 16) u80 80),Z139⟩,⟨(R u113 (R u65 Z866 65) 113),Z4146,Z7640,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2238 u108 108),(R Z6266 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z293,Z3489,(R (R Z7173 u16 16) u80 80),Z293⟩,⟨(R u93 Z1076 93),(R (R Z4408 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R (R Z5555 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u45 Z2395 45),Z6426,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3674,(R Z7336 u108 108),(R Z405 u80 80)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4671,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z1870 u108 108),Z5960,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2557 113),(R Z6576 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2933 113),(R (R Z6787 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z590 u16 16),Z3991,(R (R Z7484 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1419,Z4981,Z1419,Z1419⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z176,Z3317,Z6955,Z176⟩,⟨Z926,Z4202,Z7661,Z926⟩,⟨Z1553,(R (R Z5281 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2267 u60 60),(R (R Z6305 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),Z3536,Z7202,(R Z323 u39 39)⟩,⟨Z1116,Z4471,Z1116,Z1116⟩,⟨(R Z1786 u39 39),Z5619,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6464,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z478,Z3722,(R (R Z7403 u16 16) u80 80),Z478⟩,⟨(R u29 Z1261 29),Z4736,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1946,Z5998,Z1946,Z1946⟩,⟨(R u113 Z2604 113),Z6616,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3011,Z6827,(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4036 u56 56) u120 120),Z7516,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5088,Z1451,Z1451⟩,⟨Z2159,Z6192,Z2159,Z2159⟩⟩,⟨⟨(R u65 Z227 65),Z3357,(R Z7061 u108 108),(R u65 Z227 65)⟩,⟨Z980,(R (R Z4238 u56 56) u120 120),(R Z7714 u108 108),Z980⟩,⟨(R u93 Z1591 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3578,(R Z7258 u108 108),(R u103 Z345 103)⟩,⟨Z1146,Z4526,Z1146,Z1146⟩,⟨Z1824,(R (R Z5694 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6502,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z506,Z3765,(R (R Z7420 u16 16) u80 80),Z506⟩,⟨Z1322,(R (R Z4764 u56 56) u120 120),Z1322,Z1322⟩,⟨Z1971,Z6038,Z1971,Z1971⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6664,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3038,(R (R Z6886 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z724,Z4098,Z7568,Z724⟩,⟨(R u93 Z1486 93),Z5137,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2191,(R (R Z6236 u16 16) u80 80),Z2191,Z2191⟩⟩,⟨⟨Z270,Z3433,Z7085,Z270⟩,⟨(R u84 Z1030 84),Z4351,(R Z7818 u108 108),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6382,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z377 u16 16),Z3620,(R (R Z7305 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1178,(R (R Z4576 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1841,(R (R Z5779 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z541,Z3821,(R (R Z7438 u16 16) u80 80),Z541⟩,⟨Z1356,(R (R Z4822 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u103 Z2019 103),Z6080,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2752 62),Z6720,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u103 Z2829 103),Z6770,(R u1 Z11 1)⟩,⟨Z568,Z3879,(R (R (R Z7461 u16 16) u80 80) u108 108),Z568⟩,⟨Z1395,Z4911,Z1395,Z1395⟩,⟨(R u103 Z2060 103),Z6130,(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z150,(R u64 Z3216 64),(R (R (R Z6939 u16 16) u80 80) u108 108),Z150⟩,⟨Z883,Z4155,(R Z7645 u108 108),Z883⟩,⟨(R u29 Z1506 29),Z5224,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2243,Z6276,Z2243,Z2243⟩⟩,⟨⟨Z297,Z3496,(R (R Z7188 u16 16) u80 80),Z297⟩,⟨(R u93 Z1088 93),Z4427,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1754,(R (R Z5573 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u109 Z2411 109),Z6434,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3689,Z7348,(R u65 Z434 65)⟩,⟨Z1229,Z4691,Z1229,Z1229⟩,⟨(R u109 Z1906 109),(R (R Z5972 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6584,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 Z2952 62),Z6801,(R u65 Z34 65)⟩,⟨Z599,Z4002,Z7492,Z599⟩,⟨(R (R Z1439 u20 20) u60 60),Z5014,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2122 109),Z6162,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3323,Z6974,(R u84 Z181 84)⟩,⟨Z953,Z4210,(R Z7669 u108 108),Z953⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2299 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3545,Z7209,(R u103 Z330 103)⟩,⟨Z1121,Z4487,Z1121,Z1121⟩,⟨(R u103 Z1796 103),(R (R Z5643 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6472,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z489,Z3730,(R (R Z7407 u16 16) u80 80),Z489⟩,⟨(R u93 Z1287 93),Z4741,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z6632 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3021 u60 60),Z6842,(R u65 Z66 65)⟩,⟨(R Z692 u16 16),Z4051,(R Z7524 u108 108),(R Z692 u16 16)⟩,⟨(R u124 Z1455 124),Z5092,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2172,Z6202,Z2172,Z2172⟩⟩,⟨⟨Z247,Z3378,(R (R Z7071 u16 16) u80 80),Z247⟩,⟨(R u84 Z1018 84),Z4251,Z7744,(R u84 Z1018 84)⟩,⟨(R u93 Z1595 93),Z5454,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2322 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z354,Z3586,Z7278,Z354⟩,⟨Z1151,(R (R Z4538 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6510,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z510,Z3793,(R (R Z7425 u16 16) u80 80),Z510⟩,⟨Z1328,Z4774,Z1328,Z1328⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨Z2681,Z6676,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3080 124),(R (R Z6902 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z749 u16 16),Z4118,(R Z7581 u108 108),(R Z749 u16 16)⟩,⟨(R u93 Z1490 93),Z5148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2209,Z6244,Z2209,Z2209⟩⟩,⟨⟨Z281,Z3452,Z7092,Z281⟩,⟨(R u84 Z1034 84),Z4370,Z7834,(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6402,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z382,Z3639,Z7310,Z382⟩,⟨Z1190,Z4594,Z1190,Z1190⟩,⟨Z1850,(R (R Z5803 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6548,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z545,Z3830,(R (R Z7442 u16 16) u80 80),Z545⟩,⟨Z1360,(R (R Z4834 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u103 Z2024 103),Z6090,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2770,(R Z6724 u108 108),Z2770,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u103 Z2833 103),(R (R Z6779 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z575,Z3885,(R (R (R Z7468 u16 16) u80 80) u108 108),Z575⟩,⟨Z1407,(R (R Z4933 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2067,Z6138,Z2067,Z2067⟩⟩,⟨⟨(R Z164 u20 20),(R Z3258 u128 128),(R (R Z6944 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z906 u20 20),Z4171,Z7649,(R Z906 u20 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5241,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2249,Z6288,Z2249,Z2249⟩⟩,⟨⟨Z302,Z3503,(R (R Z7192 u16 16) u80 80),Z302⟩,⟨Z1098,Z4442,Z1098,Z1098⟩,⟨Z1758,Z5597,Z1758,Z1758⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R Z7370 u108 108),(R u65 Z447 65)⟩,⟨Z1235,(R (R Z4696 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z2975 124),Z6818,(R u1 Z38 1)⟩,⟨(R Z615 u108 108),Z4012,Z7503,(R Z615 u108 108)⟩,⟨(R u124 Z1443 124),Z5042,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2138,(R (R Z6174 u16 16) u80 80),Z2138,Z2138⟩⟩,⟨⟨Z185,Z3333,Z6987,Z185⟩,⟨(R Z959 u20 20),Z4218,Z7674,(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),Z5418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z334,Z3563,Z7228,Z334⟩,⟨Z1134,Z4495,Z1134,Z1134⟩,⟨(R u103 Z1809 103),Z5656,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2492 49),Z6482,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z497,Z3738,(R (R Z7412 u16 16) u80 80),Z497⟩,⟨Z1304,(R (R Z4747 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1961,Z6014,Z1961,Z1961⟩,⟨Z2626,(R Z6642 u108 108),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3029 124),Z6850,(R u65 Z70 65)⟩,⟨Z696,Z4071,(R Z7546 u108 108),Z696⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5106,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2182,Z6210,Z2182,Z2182⟩⟩,⟨⟨Z261,Z3393,(R (R (R Z7075 u16 16) u80 80) u108 108),Z261⟩,⟨(R u84 Z1022 84),Z4319,(R Z7750 u108 108),(R u84 Z1022 84)⟩,⟨Z1637,Z5464,Z1637,Z1637⟩,⟨(R u109 Z2326 109),Z6358,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z360,Z3594,(R (R Z7296 u16 16) u80 80),Z360⟩,⟨Z1160,Z4551,Z1160,Z1160⟩,⟨Z1832,Z5733,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z519,Z3799,(R (R Z7429 u16 16) u80 80),Z519⟩,⟨Z1343,Z4800,Z1343,Z1343⟩,⟨(R u103 Z2007 103),Z6060,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2713 113),Z6692,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6917 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z771 u80 80),Z4130,(R Z7614 u108 108),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2214,Z6250,Z2214,Z2214⟩⟩,⟨⟨Z285,Z3458,(R Z7111 u108 108),Z285⟩,⟨(R u84 Z1038 84),Z4384,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,(R (R Z5528 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u109 Z2360 109),Z6410,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z392,Z3645,Z7316,Z392⟩,⟨Z1197,(R (R Z4607 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1857,(R (R Z5843 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z551,Z3852,(R (R Z7447 u16 16) u80 80),Z551⟩,⟨Z1368,Z4849,Z1368,Z1368⟩,⟨(R u103 Z2028 103),Z6102,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2783 u120 120),(R (R Z6733 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2916 u61 61),(R (R Z6783 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z585,Z3975,(R (R (R Z7472 u16 16) u80 80) u108 108),Z585⟩,⟨Z1411,(R (R Z4962 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2083,Z6146,Z2083,Z2083⟩⟩,⟨⟨Z172,Z3263,Z6950,Z172⟩,⟨(R u84 Z922 84),Z4187,Z7654,(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2257,(R (R Z6300 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z314,Z3528,(R (R Z7197 u16 16) u80 80),Z314⟩,⟨Z1108,(R (R Z4455 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨Z2435,Z6456,Z2435,Z2435⟩⟩,⟨⟨Z466,Z3715,(R (R Z7399 u16 16) u80 80),Z466⟩,⟨(R u84 Z1244 84),(R (R Z4719 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z2988 124),(R Z6822 u108 108),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4031,Z7510,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1447 84),Z5058,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2153,Z6184,Z2153,Z2153⟩⟩,⟨⟨Z194,Z3351,(R Z7017 u108 108),Z194⟩,⟨(R u84 Z968 84),Z4230,Z7692,(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2314 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3572,Z7233,(R u103 Z341 103)⟩,⟨Z1142,Z4514,Z1142,Z1142⟩,⟨Z1820,(R (R Z5668 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z6494,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z501,Z3759,(R (R (R Z7416 u16 16) u80 80) u108 108),Z501⟩,⟨Z1315,Z4755,Z1315,Z1315⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨(R (R Z2652 u20 20) u60 60),Z6656,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3033 124),(R Z6863 u108 108),(R u1 Z89 1)⟩,⟨(R Z719 u80 80),Z4083,Z7552,(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5118,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2186 u108 108),Z6220,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z266,Z3408,(R (R Z7079 u16 16) u80 80),Z266⟩,⟨(R u84 Z1026 84),Z4332,(R Z7776 u108 108),(R u84 Z1026 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5474,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2331 45),Z6368,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z369,Z3614,(R (R (R Z7300 u16 16) u80 80) u108 108),Z369⟩,⟨Z1169,Z4564,Z1169,Z1169⟩,⟨Z1836,(R (R Z5749 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z529,Z3811,(R (R Z7434 u16 16) u80 80),Z529⟩,⟨Z1352,Z4814,Z1352,Z1352⟩,⟨(R u103 Z2012 103),Z6070,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2734,Z6714,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6927,(R u65 Z127 65)⟩,⟨Z776,Z4138,Z7635,Z776⟩,⟨(R u93 Z1498 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2231,Z6258,Z2231,Z2231⟩⟩,⟨⟨Z289,Z3464,Z7132,Z289⟩,⟨Z1042,Z4398,Z1042,Z1042⟩,⟨Z1734,Z5541,Z1734,Z1734⟩,⟨(R u45 Z2383 45),Z6418,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3652,(R Z7325 u108 108),(R Z401 u80 80)⟩,⟨Z1203,Z4655,Z1203,Z1203⟩,⟨(R Z1866 u108 108),(R (R Z5865 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z559,Z3861,(R (R Z7451 u16 16) u80 80),Z559⟩,⟨Z1375,(R (R Z4864 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2043,(R (R Z6110 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2813 u39 39),Z6766,(R u1 Z5 1)⟩,⟨Z564,Z3875,(R (R Z7457 u16 16) u80 80),Z564⟩,⟨Z1385,(R (R Z4894 u56 56) u120 120),Z1385,Z1385⟩,⟨(R (R Z2055 u39 39) u56 56),Z6122,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩⟩,⟨⟨Z141,(R u64 (R u62 Z3169 62) 64),(R (R Z6936 u16 16) u80 80),Z141⟩,⟨(R u113 (R u65 Z872 65) 113),Z4151,Z7641,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5213,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2239 u108 108),(R Z6268 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z294,Z3491,Z7174,Z294⟩,⟨(R u93 Z1077 93),Z4422,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,(R (R Z5568 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u45 Z2398 45),Z6428,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z406,Z3675,Z7341,Z406⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4677 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u45 Z1879 45),Z5962,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2934 113),(R (R Z6788 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z591 u16 16),Z3992,(R (R Z7486 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1425,(R (R Z4987 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3318,Z6956,(R u84 Z177 84)⟩,⟨Z927,Z4203,Z7665,Z927⟩,⟨(R u29 Z1554 29),Z5292,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2268 u60 60),(R (R Z6306 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z3538,Z7203,(R Z325 u39 39)⟩,⟨Z1117,Z4475,Z1117,Z1117⟩,⟨(R Z1787 u39 39),(R (R Z5621 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6466 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z483,Z3725,(R (R (R Z7404 u16 16) u80 80) u108 108),Z483⟩,⟨(R u29 Z1266 29),Z4737,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1947,Z6000,Z1947,Z1947⟩,⟨(R u113 Z2605 113),Z6618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3012,Z6831,(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4046,Z7518,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z5089,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2161,Z6194,Z2161,Z2161⟩⟩,⟨⟨(R u65 Z232 65),Z3359,(R (R Z7068 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z988,(R (R Z4239 u56 56) u120 120),(R Z7741 u108 108),Z988⟩,⟨(R u93 Z1592 93),Z5442,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2319 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3581,Z7259,(R u103 Z346 103)⟩,⟨Z1147,Z4527,Z1147,Z1147⟩,⟨Z1825,(R (R Z5698 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6504,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z507,Z3767,(R (R Z7421 u16 16) u80 80),Z507⟩,⟨Z1323,Z4769,Z1323,Z1323⟩,⟨Z1972,(R (R Z6042 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u124 Z2668 124),Z6666,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3043,Z6889,(R u1 Z100 1)⟩,⟨(R Z745 u16 16),(R (R Z4106 u56 56) u120 120),(R Z7571 u108 108),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),Z5139,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2197,Z6238,Z2197,Z2197⟩⟩,⟨⟨Z275,Z3434,Z7086,Z275⟩,⟨(R u84 Z1031 84),(R (R Z4354 u56 56) u120 120),(R Z7823 u108 108),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5499 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3632,Z7307,(R Z378 u16 16)⟩,⟨Z1180,Z4586,Z1180,Z1180⟩,⟨Z1845,(R (R Z5785 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2526 49),(R Z6542 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z542,Z3823,(R (R Z7439 u16 16) u80 80),Z542⟩,⟨Z1357,Z4828,Z1357,Z1357⟩,⟨(R u103 Z2020 103),Z6082,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2753,Z6721,Z2753,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u103 Z2830 103),Z6771,(R u1 Z18 1)⟩,⟨Z569,Z3881,(R (R Z7462 u16 16) u80 80),Z569⟩,⟨Z1396,(R (R Z4917 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u103 Z2061 103),Z6132,(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z159,(R Z3237 u61 61),(R (R Z6940 u16 16) u80 80),Z159⟩,⟨Z900,Z4156,Z7646,Z900⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5225,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2244,Z6280,Z2244,Z2244⟩⟩,⟨⟨Z298,Z3498,(R (R Z7189 u16 16) u80 80),Z298⟩,⟨Z1091,Z4431,Z1091,Z1091⟩,⟨Z1755,(R (R Z5577 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z6436,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,Z7350,(R u65 Z440 65)⟩,⟨Z1230,(R (R Z4693 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5974,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2577 49),Z6586,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨Z35,Z2956,Z6806,Z35⟩,⟨(R Z612 u80 80),Z4006,(R Z7494 u108 108),(R Z612 u80 80)⟩,⟨Z1440,(R (R Z5017 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2128 109),Z6164,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z182,Z3324,(R Z6975 u108 108),Z182⟩,⟨Z954,Z4211,(R Z7670 u108 108),Z954⟩,⟨(R u29 Z1564 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2301 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z331,Z3546,Z7224,Z331⟩,⟨Z1124,Z4488,Z1124,Z1124⟩,⟨(R u103 Z1798 103),(R (R Z5649 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6474,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z491,Z3733,(R (R Z7408 u16 16) u80 80),Z491⟩,⟨(R u93 Z1292 93),Z4742,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R Z6636 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3023 u60 60),Z6843,(R u65 Z67 65)⟩,⟨(R Z693 u16 16),Z4054,Z7525,(R Z693 u16 16)⟩,⟨(R u84 Z1456 84),Z5093,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2179,Z6204,Z2179,Z2179⟩⟩,⟨⟨Z255,Z3382,(R (R Z7072 u16 16) u80 80),Z255⟩,⟨(R u84 Z1019 84),Z4314,Z7746,(R u84 Z1019 84)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u109 Z2323 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z356,Z3589,(R (R Z7293 u16 16) u80 80),Z356⟩,⟨Z1154,(R (R Z4539 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1829,(R (R Z5713 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z6512,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z511,Z3794,(R (R Z7426 u16 16) u80 80),Z511⟩,⟨Z1330,Z4775,Z1330,Z1330⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3082 124),Z6903,(R u1 Z104 1)⟩,⟨Z750,Z4119,(R Z7590 u108 108),Z750⟩,⟨(R u93 Z1491 93),Z5150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2210,Z6246,Z2210,Z2210⟩⟩,⟨⟨Z282,Z3454,Z7093,Z282⟩,⟨(R u84 Z1035 84),Z4376,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2356 109),Z6404,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z383,Z3641,Z7311,Z383⟩,⟨Z1193,Z4595,Z1193,Z1193⟩,⟨Z1851,(R (R Z5807 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6550,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z546,Z3841,(R (R Z7444 u16 16) u80 80),Z546⟩,⟨Z1362,Z4839,Z1362,Z1362⟩,⟨(R u103 Z2025 103),Z6092,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2779,Z6726,Z2779,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2835 u120 120),(R (R Z6780 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z579,Z3922,(R (R (R Z7469 u16 16) u80 80) u108 108),Z579⟩,⟨Z1408,Z4953,Z1408,Z1408⟩,⟨Z2069,Z6140,Z2069,Z2069⟩⟩,⟨⟨(R Z165 u20 20),(R Z3259 u128 128),Z6946,(R Z165 u20 20)⟩,⟨(R Z907 u20 20),(R (R Z4174 u56 56) u120 120),Z7650,(R Z907 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2251,(R (R Z6294 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z303,Z3505,(R (R Z7193 u16 16) u80 80),Z303⟩,⟨Z1099,Z4448,Z1099,Z1099⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z455,Z3710,(R Z7378 u108 108),Z455⟩,⟨(R u84 Z1238 84),Z4706,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1925,Z5984,Z1925,Z1925⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z2976 124),Z6819,(R u1 Z39 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4013,(R Z7505 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1444 84),(R (R Z5043 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2150,(R (R Z6176 u16 16) u80 80),Z2150,Z2150⟩⟩,⟨⟨(R u84 Z186 84),Z3335,(R Z6994 u108 108),(R u84 Z186 84)⟩,⟨(R Z960 u20 20),Z4219,Z7676,(R Z960 u20 20)⟩,⟨(R u29 Z1568 29),Z5421,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2308 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3566,Z7229,(R u103 Z335 103)⟩,⟨Z1135,(R (R Z4498 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1815,Z5658,Z1815,Z1815⟩,⟨(R u49 Z2494 49),Z6484,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z498,Z3741,(R (R Z7413 u16 16) u80 80),Z498⟩,⟨Z1307,Z4751,Z1307,Z1307⟩,⟨Z1962,Z6016,Z1962,Z1962⟩,⟨Z2628,(R Z6644 u108 108),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3030 124),(R Z6856 u108 108),(R u65 Z71 65)⟩,⟨Z714,Z4074,(R Z7547 u108 108),Z714⟩,⟨(R u29 Z1469 29),Z5110,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2183 u108 108),Z6214,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z262,Z3395,(R (R Z7076 u16 16) u80 80),Z262⟩,⟨(R u84 Z1023 84),Z4322,(R Z7752 u108 108),(R u84 Z1023 84)⟩,⟨Z1643,Z5466,Z1643,Z1643⟩,⟨(R u109 Z2328 109),Z6360,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z363,Z3595,(R (R Z7297 u16 16) u80 80),Z363⟩,⟨Z1161,Z4553,Z1161,Z1161⟩,⟨Z1833,(R (R Z5734 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6522,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z522,Z3800,(R (R Z7430 u16 16) u80 80),Z522⟩,⟨Z1347,Z4803,Z1347,Z1347⟩,⟨(R u103 Z2008 103),Z6062,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u124 Z3100 124) u128 128),Z6918,(R u65 Z118 65)⟩,⟨(R Z772 u80 80),Z4132,Z7618,(R Z772 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2215,Z6252,Z2215,Z2215⟩⟩,⟨⟨Z286,Z3460,Z7112,Z286⟩,⟨(R u84 Z1039 84),Z4386,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨(R u109 Z2362 109),Z6412,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z395,Z3647,Z7318,Z395⟩,⟨Z1198,(R (R Z4608 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1860,(R (R Z5849 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z6558,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z555,Z3853,(R (R Z7448 u16 16) u80 80),Z555⟩,⟨Z1369,(R (R Z4855 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u103 Z2029 103),Z6104,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6736,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2921 113),(R (R Z6784 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z586 u16 16),Z3976,(R (R Z7477 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1413,Z4966,Z1413,Z1413⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u84 Z173 84),(R u64 (R u62 Z3267 62) 64),(R Z6952 u108 108),(R u84 Z173 84)⟩,⟨(R u84 Z923 84),Z4194,Z7655,(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2260,(R (R Z6301 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z317,Z3531,(R (R Z7198 u16 16) u80 80),Z317⟩,⟨Z1111,(R (R Z4456 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1763,(R (R Z5613 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u64 Z2441 64),Z6458,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z471,Z3716,(R (R Z7400 u16 16) u80 80),Z471⟩,⟨(R Z1251 u120 120),(R (R Z4720 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2992,Z6824,(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4033 u56 56) u120 120),Z7512,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5064,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2156,Z6186,Z2156,Z2156⟩⟩,⟨⟨(R u1 Z195 1),Z3352,Z7039,(R u1 Z195 1)⟩,⟨(R u84 Z969 84),Z4231,(R Z7705 u108 108),(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),Z5433,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2315 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3574,Z7248,(R u103 Z342 103)⟩,⟨Z1143,Z4516,Z1143,Z1143⟩,⟨Z1821,Z5674,Z1821,Z1821⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z502,Z3760,(R (R Z7417 u16 16) u80 80),Z502⟩,⟨Z1316,Z4756,Z1316,Z1316⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6658,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3034 124),(R Z6864 u108 108),(R u1 Z90 1)⟩,⟨(R Z720 u80 80),Z4086,Z7553,(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5123 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2187,Z6222,Z2187,Z2187⟩⟩,⟨⟨Z267,Z3417,(R (R Z7080 u16 16) u80 80),Z267⟩,⟨(R u84 Z1027 84),Z4334,(R Z7797 u108 108),(R u84 Z1027 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5475,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6374 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z372,Z3615,(R (R Z7301 u16 16) u80 80),Z372⟩,⟨Z1170,Z4568,Z1170,Z1170⟩,⟨Z1837,(R (R Z5757 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2522,Z6534,Z2522,Z2522⟩⟩,⟨⟨Z531,Z3813,(R (R Z7435 u16 16) u80 80),Z531⟩,⟨Z1353,Z4816,Z1353,Z1353⟩,⟨(R u103 Z2013 103),(R Z6074 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2742 62),(R (R Z6716 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z6932 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z830,Z4142,(R Z7636 u108 108),Z830⟩,⟨(R u93 Z1499 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2235,Z6260,Z2235,Z2235⟩⟩,⟨⟨Z290,Z3465,(R Z7153 u108 108),Z290⟩,⟨(R u29 Z1044 29),Z4402,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R (R Z5547 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u45 Z2385 45),Z6420,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z402,Z3653,Z7332,Z402⟩,⟨Z1204,(R (R Z4658 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1867,Z5954,Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6570,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z560,Z3866,(R (R Z7453 u16 16) u80 80),Z560⟩,⟨Z1380,Z4867,Z1380,Z1380⟩,⟨Z2045,(R (R Z6112 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2805,Z6752,Z2805,Z2805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u103 Z2827 103),Z6767,(R u1 Z8 1)⟩,⟨Z565,Z3876,(R (R Z7458 u16 16) u80 80),Z565⟩,⟨Z1386,(R (R Z4900 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u103 Z2057 103),Z6126,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨Z146,(R u62 (R Z3183 u61 61) 62),(R (R Z6937 u16 16) u80 80),Z146⟩,⟨(R u113 (R u65 Z875 65) 113),Z4152,Z7643,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5216,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2240 u108 108),Z6270,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z295,Z3493,Z7177,Z295⟩,⟨(R u93 Z1082 93),Z4423,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1752,Z5571,Z1752,Z1752⟩,⟨(R u109 Z2409 109),Z6430,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3677,Z7345,(R u1 Z408 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4678 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5968,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2574,Z6580,Z2574,Z2574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2942,(R (R Z6790 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z593,Z3994,Z7490,Z593⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4998 u56 56) u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2116 109),Z6158,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z178,Z3319,Z6957,Z178⟩,⟨Z934,Z4206,(R Z7667 u108 108),Z934⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z328,Z3540,Z7204,Z328⟩,⟨Z1118,Z4476,Z1118,Z1118⟩,⟨(R Z1788 u39 39),(R (R Z5634 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6468 u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z486,Z3726,(R (R Z7405 u16 16) u80 80),Z486⟩,⟨(R u93 Z1281 93),Z4738,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R Z6002 u108 108),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6624,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3018,Z6840,(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4047,Z7520,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1453 84),Z5090,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2170,Z6198,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z233 65),Z3373,(R (R Z7069 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u84 Z1016 84),(R (R Z4240 u56 56) u120 120),Z7742,(R u84 Z1016 84)⟩,⟨(R u93 Z1593 93),Z5445,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2320 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z347,Z3582,(R Z7272 u108 108),Z347⟩,⟨Z1148,Z4534,Z1148,Z1148⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R Z6506 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z508,Z3769,(R (R Z7423 u16 16) u80 80),Z508⟩,⟨Z1325,Z4770,Z1325,Z1325⟩,⟨Z1973,(R (R Z6044 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6668,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3044,Z6893,(R u1 Z101 1)⟩,⟨(R Z747 u16 16),(R (R Z4107 u56 56) u120 120),Z7572,(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5141,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2198,Z6240,Z2198,Z2198⟩⟩,⟨⟨Z276,Z3437,(R Z7088 u108 108),Z276⟩,⟨(R u84 Z1032 84),(R (R Z4355 u56 56) u120 120),(R Z7824 u108 108),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5505 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6390,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z379 u16 16),Z3633,Z7308,(R Z379 u16 16)⟩,⟨Z1181,Z4587,Z1181,Z1181⟩,⟨Z1847,(R (R Z5798 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R Z6544 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z543,Z3824,(R (R Z7440 u16 16) u80 80),Z543⟩,⟨Z1358,Z4829,Z1358,Z1358⟩,⟨(R u103 Z2021 103),Z6086,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2754 62),Z6722,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2831,(R Z6772 u108 108),(R u65 Z19 65)⟩,⟨Z573,Z3883,(R (R Z7464 u16 16) u80 80),Z573⟩,⟨Z1402,Z4927,Z1402,Z1402⟩,⟨(R u103 Z2063 103),Z6134,(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨(R Z162 u20 20),Z3254,(R (R Z6941 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R Z904 u20 20),Z4162,Z7647,(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2246,Z6282,Z2246,Z2246⟩⟩,⟨⟨Z299,Z3500,(R (R Z7190 u16 16) u80 80),Z299⟩,⟨Z1095,Z4432,Z1095,Z1095⟩,⟨Z1756,(R (R Z5583 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6438,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3694,(R Z7355 u108 108),(R u65 Z441 65)⟩,⟨(R u84 Z1232 84),(R (R Z4694 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5978,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 Z2965 62),Z6809,(R u1 Z36 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4008,Z7495,(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1441 84),(R (R Z5025 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2133,Z6170,Z2133,Z2133⟩⟩,⟨⟨(R u84 Z183 84),Z3325,Z6982,(R u84 Z183 84)⟩,⟨(R Z957 u20 20),Z4214,(R Z7671 u108 108),(R Z957 u20 20)⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2302 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z332,Z3547,Z7225,Z332⟩,⟨Z1127,Z4491,Z1127,Z1127⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z6476,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z492,Z3735,(R (R Z7409 u16 16) u80 80),Z492⟩,⟨(R u93 Z1293 93),Z4744,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨(R u113 Z2616 113),(R Z6638 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3026 124),Z6848,(R u65 Z68 65)⟩,⟨(R Z694 u16 16),Z4062,(R Z7532 u108 108),(R Z694 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5096,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2180,(R Z6206 u108 108),Z2180,Z2180⟩⟩,⟨⟨Z256,Z3385,(R (R Z7073 u16 16) u80 80),Z256⟩,⟨(R u84 Z1020 84),Z4316,(R Z7748 u108 108),(R u84 Z1020 84)⟩,⟨(R u64 Z1624 64),Z5459,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z357,Z3591,(R (R Z7294 u16 16) u80 80),Z357⟩,⟨Z1155,(R (R Z4540 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1830,Z5718,Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3795,(R (R (R Z7427 u16 16) u80 80) u108 108),Z512⟩,⟨Z1332,(R (R Z4780 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u103 Z2004 103),Z6054,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2705 u61 61),Z6680,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3087 124),Z6905,(R u65 Z115 65)⟩,⟨Z767,Z4122,Z7592,Z767⟩,⟨(R u93 Z1492 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2211,Z6248,Z2211,Z2211⟩⟩,⟨⟨Z283,Z3455,(R Z7100 u108 108),Z283⟩,⟨(R u84 Z1036 84),Z4378,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z385,Z3642,(R Z7313 u108 108),Z385⟩,⟨Z1195,Z4603,Z1195,Z1195⟩,⟨Z1854,(R (R Z5813 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z547,Z3843,(R (R Z7445 u16 16) u80 80),Z547⟩,⟨Z1364,Z4840,Z1364,Z1364⟩,⟨(R u103 Z2026 103),Z6094,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6727,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R (R Z6781 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z580,Z3973,(R (R (R Z7470 u16 16) u80 80) u108 108),Z580⟩,⟨Z1409,Z4956,Z1409,Z1409⟩,⟨Z2074,(R Z6142 u108 108),Z2074,Z2074⟩⟩,⟨⟨(R Z166 u20 20),(R Z3260 u128 128),Z6948,(R Z166 u20 20)⟩,⟨(R u84 Z920 84),(R (R Z4175 u56 56) u120 120),Z7652,(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),Z5246,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2253,(R (R Z6296 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z306,Z3506,(R (R (R Z7195 u16 16) u80 80) u108 108),Z306⟩,⟨Z1102,Z4451,Z1102,Z1102⟩,⟨Z1760,(R (R Z5604 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6452,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z459,Z3712,(R Z7380 u108 108),Z459⟩,⟨(R u84 Z1239 84),Z4707,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u49 Z2588 49),(R Z6602 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z2986 124),Z6820,(R u1 Z40 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4016,Z7506,(R (R Z617 u80 80) u108 108)⟩,⟨Z1445,(R (R Z5047 u56 56) u120 120),Z1445,Z1445⟩,⟨Z2151,Z6178,Z2151,Z2151⟩⟩,⟨⟨(R u84 Z187 84),Z3337,Z6996,(R u84 Z187 84)⟩,⟨Z962,Z4226,Z7689,Z962⟩,⟨(R u29 Z1569 29),Z5422,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u103 Z336 103),Z3569,Z7230,(R u103 Z336 103)⟩,⟨Z1137,(R (R Z4499 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1818,(R (R Z5659 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2496 49),Z6486,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z499,Z3756,(R (R Z7414 u16 16) u80 80),Z499⟩,⟨Z1309,Z4753,Z1309,Z1309⟩,⟨Z1963,Z6018,Z1963,Z1963⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6648 u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3031 124),Z6857,Z87⟩,⟨Z715,Z4075,(R Z7548 u108 108),Z715⟩,⟨(R u29 Z1470 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2184 u108 108),Z6216,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨Z263,Z3397,(R (R Z7077 u16 16) u80 80),Z263⟩,⟨(R u84 Z1024 84),Z4327,(R Z7769 u108 108),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),(R (R Z5469 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2329,Z6362,Z2329,Z2329⟩⟩,⟨⟨Z365,Z3596,(R (R Z7298 u16 16) u80 80),Z365⟩,⟨Z1165,Z4555,Z1165,Z1165⟩,⟨Z1834,(R (R Z5739 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z524,Z3808,(R (R Z7431 u16 16) u80 80),Z524⟩,⟨Z1348,Z4804,Z1348,Z1348⟩,⟨(R u103 Z2009 103),Z6066,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2720 113),Z6704,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6921,(R u65 Z125 65)⟩,⟨(R Z773 u80 80),Z4134,Z7633,(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2229,Z6254,Z2229,Z2229⟩⟩,⟨⟨Z287,Z3462,(R Z7121 u108 108),Z287⟩,⟨(R u84 Z1040 84),Z4388,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1730,Z5537,Z1730,Z1730⟩,⟨(R u109 Z2364 109),Z6414,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z398,Z3649,Z7320,Z398⟩,⟨Z1199,Z4618,Z1199,Z1199⟩,⟨Z1863,(R (R Z5853 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z556,Z3854,(R (R Z7449 u16 16) u80 80),Z556⟩,⟨Z1370,Z4859,Z1370,Z1370⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R Z2785 u126 126),Z6740,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2927 113),(R (R Z6785 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z587 u16 16),Z3980,(R (R Z7480 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1414,Z4969,Z1414,Z1414⟩,⟨(R u45 Z2089 45),Z6150,(R u45 Z2089 45),(R u45 Z2089 45)⟩⟩,⟨⟨Z174,(R u64 (R u62 Z3268 62) 64),Z6953,Z174⟩,⟨(R u84 Z924 84),Z4195,Z7657,(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2263 u60 60),(R (R Z6302 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z321,Z3533,(R (R Z7199 u16 16) u80 80),Z321⟩,⟨Z1113,Z4466,Z1113,Z1113⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u64 Z2452 64),Z6460,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z472,Z3718,(R (R Z7401 u16 16) u80 80),Z472⟩,⟨Z1254,Z4733,Z1254,Z1254⟩,⟨Z1940,Z5994,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6610,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2997 u126 126),Z6825,(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4034 u56 56) u120 120),Z7513,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1449 124),Z5068,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2157,Z6188,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z221 65),Z3353,(R (R Z7053 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z970 84),Z4234,Z7707,(R u84 Z970 84)⟩,⟨(R u93 Z1583 93),Z5434,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2316 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z343,Z3575,(R Z7250 u108 108),Z343⟩,⟨Z1144,Z4518,Z1144,Z1144⟩,⟨Z1822,(R (R Z5676 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6498,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z503,Z3762,(R (R Z7418 u16 16) u80 80),Z503⟩,⟨Z1318,Z4758,Z1318,Z1318⟩,⟨Z1969,Z6034,Z1969,Z1969⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6660,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3035 124),Z6869,(R u1 Z91 1)⟩,⟨(R Z721 u80 80),Z4087,Z7555,(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z5129,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2188 u108 108),Z6228,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z268,Z3422,Z7082,Z268⟩,⟨(R u84 Z1028 84),Z4336,(R Z7798 u108 108),(R u84 Z1028 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5477 u56 56) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3616,(R (R Z7302 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1172,(R (R Z4574 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1838,(R (R Z5770 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z536,Z3816,(R (R Z7436 u16 16) u80 80),Z536⟩,⟨Z1354,Z4817,Z1354,Z1354⟩,⟨(R u103 Z2015 103),(R Z6076 u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2744,Z6718,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u109 (R u93 Z3147 93) 109),(R (R Z6933 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4143,Z7637,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5208,Z1500,Z1500⟩,⟨(R Z2236 u108 108),Z6262,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z291,Z3467,(R Z7154 u108 108),Z291⟩,⟨(R u29 Z1056 29),Z4403,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨(R u45 Z2386 45),(R Z6422 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3671,Z7333,(R Z403 u80 80)⟩,⟨Z1209,(R (R Z4659 u56 56) u120 120),Z1209,Z1209⟩,⟨(R Z1868 u108 108),Z5956,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2555 113),Z6572,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z561,Z3868,(R (R (R Z7454 u16 16) u80 80) u108 108),Z561⟩,⟨Z1381,(R (R Z4872 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6757 u108 108),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41064 ok41064)
