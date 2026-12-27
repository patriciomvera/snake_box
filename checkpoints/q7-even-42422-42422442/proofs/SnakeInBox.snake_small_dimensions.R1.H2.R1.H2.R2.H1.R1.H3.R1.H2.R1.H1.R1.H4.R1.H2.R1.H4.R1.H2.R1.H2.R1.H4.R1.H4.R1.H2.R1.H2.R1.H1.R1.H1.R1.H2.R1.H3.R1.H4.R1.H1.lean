import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s28313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 783720896249823260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 47834057990151) (lf 864791190456238134) (lf 47834057990151) (lf 47834057990151)) (node (lf 139654017663206) (lf 828753601303609382) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1188963496369373188) (lf 107213659291678) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189349391) (lf 1144030862041055260) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307415701) (lf 14227767374) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658288700) (lf 1130537660042870852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 139651063988300) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 12886278208) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 1130504670667014152) (lf 6510321741) (lf 6510321741)) (node (lf 3490067) (lf 1062924286098276360) (lf 3490067) (lf 3490067))) (node (node (lf 48932092846089) (lf 774702704026288152) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140541) (lf 98967723868206) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 954858784151683100) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613961) (lf 9298122883533751631926) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242088) (lf 1130538757541249062) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342651529) (lf 11275624524) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260774) (lf 774711505488019486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 14227996756) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099734106302) (lf 1130538759688732742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 954862087250813074) (lf 917571) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 16912810108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 1130538755527983112) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 9002758786880050085908) (lf 3309861) (lf 3309861))) (node (node (lf 221195) (lf 9371729699350954491928) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 95663954690094) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 1044920335634071572) (lf 16577847527) (lf 16577847527)) (lf 3490127))) (node (node (node (lf 4630814725) (lf 954852741401444376) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 963870381587218460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601153036) (lf 105559559356480) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135041812513980628) (lf 130852286480432) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 94568939520044) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 864777997390446622) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 17046683744) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 1130534363923857512) (lf 17249059068) (lf 17249059068))) (node (node (lf 118208171548823) (lf 819738698689249304) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 819749696624312364) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 891797947766325260) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 9445804912619148918820) (lf 3506479) (lf 3506479))) (node (node (lf 999903581552459918) (lf 963853888912998424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1135002771931267118) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 828747553654112278) (lf 1925227) (lf 1925227)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 98966985670684) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 6443073564) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 12885819456) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365750) (lf 1071957876786708536) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9597722761) (lf 1144009973803499566) (lf 9597722761) (lf 9597722761)) (node (lf 134702591025317) (lf 1144001175227334686) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007691) (lf 138005084799003) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 1099009161364930670) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301653) (lf 711652309242986520) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 954857684640317484) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 698140415144149006) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 9445840952411284226104) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 98962489573428) (lf 614467) (lf 614467)) (node (lf 139104127590573) (lf 1130538756467507222) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 94563100622876) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 963870381587398710) (lf 15503909063) (lf 15503909063)) (node (lf 139654017630382) (lf 891803996086911014) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 145137145552902) (lf 107212987547678) (lf 145137145552902) (lf 145137145552902)) (node (lf 34637904994319) (lf 1135024762163740700) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406084) (lf 1144031961552699470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224653533) (lf 1153059506470518852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46732801155093) (lf 139651063988302) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1376332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 1130512367248523272) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 9445804897225986129928) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 774702706307989528) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 819750796135940142) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 738675560972320788) (lf 7986815079) (lf 7986815079)) (lf 3260743))) (node (node (node (lf 1335443) (lf 878288798956634136) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 11677319196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908873) (lf 1135007169977778230) (lf 1908873) (lf 1908873)) (node (lf 16577896691) (lf 138001057775664) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 11275624560) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 117655261151318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105473) (lf 1130531064315183192) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 139651063988336) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 7822203208151649861676) (lf 31339772813337) (lf 31339772813337)) (node (lf 6375989279) (lf 698139315498287116) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 9003056024455457079316) (lf 3227943) (lf 3227943))) (node (node (lf 1946329101) (lf 864774696439644184) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 95663954706478) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 1071941933398343700) (lf 16577781927) (lf 16577781927)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 1144014369366392860) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 7896161332227578953792) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298262528114529304756) (lf 138005084799024) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863667727) (lf 11544059948) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 86867861684254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549287205854937112) (lf 139654889193596) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17249059008) (lf 1130538761970434152) (lf 17249059008) (lf 17249059008))) (node (node (lf 118208171532435) (lf 954846689523630104) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973658265) (lf 864785691690139692) (lf 101716973658265) (lf 101716973658265)) (node (lf 1876131) (lf 1044920335097200652) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 9445804913718660546598) (lf 3244337) (lf 3244337))) (node (node (lf 6509813789) (lf 1134990677303214104) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 139649654702126) (lf 8657575985) (lf 8657575985)) (node (lf 15906726059) (lf 891797948437413910) (lf 15906726059) (lf 15906726059)) (lf 3473761))) (node (node (node (lf 2617434119) (lf 13086867484) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 139646433067036) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 639052) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372058511608756486326) (lf 1153059505665212472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9530605704) (lf 12214362166) (lf 9530605704) (lf 9530605704)) (node (lf 134702322458773) (lf 963864889532268588) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 698136016694919176) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1130538762373087342) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 86871619387416) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 7896161321232462676012) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 85221681004558) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 9076843038133824847960) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 864777994168942620) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 12080234548) (lf 1663171) (lf 1663171)) (node (lf 138554371817644) (lf 828752501791981604) (lf 138554371817644) (lf 138554371817644)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 94564442800156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15637995717) (lf 963870381587415094) (lf 15637995717) (lf 15637995717)) (node (lf 62129856946225) (lf 1044926383417786406) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268778631) (lf 10940039198) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 138546787385372) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 139646433230926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 1130531063107223622) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 116559507750996) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 1130531058946473992) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 9002677718788222386190) (lf 3522845) (lf 3522845))) (node (node (lf 828746454143238280) (lf 6715398552731947221016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 864786791201767470) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 828747553519894548) (lf 7449927719) (lf 7449927719)) (lf 3391821))) (node (node (node (lf 872488965) (lf 783709901133471768) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 963869282075574300) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181295691) (lf 139650191573046) (lf 7181295691) (lf 7181295691)) (node (lf 9224480056519836713138) (lf 138001997414448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932939) (lf 139651064332414) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 94568603549726) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804250415255) (lf 1144031961552912470) (lf 135804250415255) (lf 135804250415255)) (node (lf 70927023743073) (lf 1130534362850115672) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 47832447049751) (lf 17046986878) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331252) (lf 810742496027377708) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114587295) (lf 738675560435449868) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 7305658333195195957270) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663780156267462668) (lf 105563317338136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 954858786031042606) (lf 12953575599) (lf 12953575599)) (node (lf 1621357445551800420) (lf 1107970730417373204) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 1144021517937393688) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 963875879145439260) (lf 15772000427) (lf 15772000427)) (node (lf 12322920480632667160590) (lf 963875879816708160) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 65428660084791) (lf 882806692436803640) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 9961593105864873598986) (lf 864786796906020910) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64325255864357) (lf 954849988864278558) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 137998775836694) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 1130534364192292972) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 1134990677302804504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516123) (lf 864785693971841068) (lf 516123) (lf 516123)) (node (lf 1892515) (lf 1071941932861472780) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 1099008059235991600) (lf 3506485) (lf 3506485))) (node (node (lf 6509797401) (lf 9298113859841822457880) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304824) (lf 819754094670823476) (lf 106115624304824) (lf 106115624304824)) (node (lf 68726792478797) (lf 1130531059885998102) (lf 68726792478797) (lf 68726792478797)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 13087014940) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 7516831772) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 7516979276) (lf 64327403610181) (lf 64327403610181)) (node (lf 1007731) (lf 1130522266879852612) (lf 1007731) (lf 1007731))) (node (node (lf 5570224147) (lf 105564055928896) (lf 5570224147) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 954858789789138990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 698140414741495816) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 1130538762775740532) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 783718704340123672) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 9371909854331165917228) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 891797947900542990) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 9076870070726705397868) (lf 3506497) (lf 3506497))) (node (node (lf 88255274414894044026257412) (lf 10603446300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868503918561476612) (lf 1144013269855109172) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69826572574799) (lf 972867689868099620) (lf 69826572574799) (lf 69826572574799)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 1144008871808172060) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630345) (lf 954863184077553718) (lf 1630345) (lf 1630345)) (node (lf 70926084186217) (lf 1071947981182058534) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 92919001325701) (lf 107213927809068) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971407) (lf 139646433361948) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 117661971955796) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186097745982) (lf 1130534361642156102) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117110136316053) (lf 786499) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 139649252048992) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 8781478919489890746382) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 783709904489005080) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 864786793483468846) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 891797948303196180) (lf 16040927463) (lf 16040927463)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 864791188308672540) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 105559559340096) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724904574675183108148) (lf 138004279394352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887797121270128132100) (lf 878307491996762156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 95668115193886) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 917600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889525313) (lf 1130538760896692312) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 87421443301523) (lf 92369177509912) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 98967589650476) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695256) (lf 828747552983023628) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522861) (lf 1153011673150652452) (lf 3522861) (lf 3522861))) (node (node (lf 105014031999119) (lf 83570400526360) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 197919610052708) (lf 747682760361295894) (lf 197919610052708) (lf 197919610052708)) (lf 3391835))) (node (node (node (lf 1105927) (lf 13087604764) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1144019866924613660) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 105560633245760) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 1130522266074546232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671480967) (lf 95668451278894) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 10603986974) (lf 134702591025331) (lf 134702591025331)) (node (lf 778323) (lf 107762542403652) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1108015261108060268) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551489900678) (lf 6420178589958019465240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 94564443062316) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 1107970729880502284) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1153055653616320560) (lf 3506487) (lf 3506487))) (node (node (lf 1297089471254331416) (lf 10201464856) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922744) (lf 7896071253637961613364) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792233005) (lf 1130534358420930582) (lf 68726792233005) (lf 68726792233005)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 548892) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 963886874261880860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 917580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056435) (lf 1130533261996294212) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 1144019866924613667) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 12080971828) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 1130494775062216712) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 1153059509825962102) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 92369178198040) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 1144008871808598060) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 9445840982098098176110) (lf 3195205) (lf 3195205))) (node (node (lf 125906229469349) (lf 105564391079964) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543813) (lf 864791189114060854) (lf 15369543813) (lf 15369543813)) (node (lf 69826438094895) (lf 1098968479434702884) (lf 69826438094895) (lf 69826438094895)) (lf 3162487))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 810742494416699420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1144045712696983726) (lf 1130504672680280102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1188963496369373188) (lf 878296495940796446) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 34637904994343) (lf 117654187327516) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704738771093) (lf 117654187327566) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672121417788) (lf 1107993270875504708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29138736029715) (lf 10939662414) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424633159703) (lf 1135012670488936512) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 882790748243132424) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 1152996279987863560) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 1098963530759962638) (lf 15369543845) (lf 15369543845)) (lf 3162439))) (node (node (node (lf 1204363) (lf 13087146019) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 963865983540641820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638143173) (lf 9371909859828724056118) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242032) (lf 1153012774474874918) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1138699) (lf 11275624544) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 783718704742776862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232641372183) (lf 1144030862041284692) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099733975230) (lf 1153030366660919366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822230218758660702340) (lf 1597552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 17047027838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 1153006725885853704) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 1062930883168043028) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 98966247473176) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 11677564974) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047)) (lf 3539279))) (node (node (node (lf 9463472261) (lf 954870333587488792) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 100062001020956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 105560633098304) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513980596) (lf 130850138996784) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 43432789794827) (lf 107213927219244) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603545) (lf 1144052852273938528) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304291885248) (lf 1099005862830047336) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 118207768879239) (lf 864774695634042904) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107875993) (lf 819749697698054188) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349)) (node (lf 3522863) (lf 1153012772662280230) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140077751713934) (lf 83569326800920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1144009971320225838) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1130504671606538262) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 105564055535644) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7516815388) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 138551351017536) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280234678) (lf 1130534360702631992) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1171597) (lf 1144021519413788718) (lf 1171597) (lf 1171597)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 135250333098102) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 1130537662861443182) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 7822131139562495524888) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 963864884029276204) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 9076861041537218084932) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 9372080980121890029592) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1135006070465986612) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 1153006726825377814) (lf 138554371817700) (lf 138554371817700)) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 94563234840604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 100062001201206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 145137145552900) (lf 89620801650718) (lf 145137145552900) (lf 145137145552900)) (node (lf 61026184060943) (lf 1144031961552699420) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117540287063797563540) (lf 7516979278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345000124) (lf 972886381565771846) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801187861) (lf 963886881576763476) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 11275075662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 972862740790706184) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 8707529812508821061644) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007063) (lf 94568200896536) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107757) (lf 100067235512366) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567)) (lf 3293511))) (node (node (node (lf 1597587) (lf 92369177567256) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 1144009971319816220) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143113) (lf 1144014369366736950) (lf 15638143113) (lf 15638143113)) (node (lf 16577880275) (lf 107762541953072) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 13087604848) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 774706002426953758) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 14362083414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70927023841393) (lf 1062968269717995608) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 7895990184446622285868) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523603999) (lf 1130484879725854732) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 9003074038853966594068) (lf 3260711) (lf 3260711))) (node (node (lf 6241361941) (lf 864774696573861912) (lf 6241361941) (lf 6241361941)) (node (lf 8523341871) (lf 11677581358) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 1130534358286712852) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (node (lf 3154468875) (lf 105558217064476) (lf 3154468875) (lf 3154468875)) (node (lf 61028197523471) (lf 954868681635692608) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041811574325428) (lf 135250333057072) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9961448981879698046982) (lf 13087637548) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 86868935426078) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 85221278965768) (lf 14564384981) (lf 14564384981)) (node (lf 17249042624) (lf 1153049058358591592) (lf 17249042624) (lf 17249042624))) (node (node (lf 100615985488007) (lf 963853888912588824) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288604825) (lf 7822284272944942678060) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 1062950674377408560) (lf 3309873) (lf 3309873))) (node (node (lf 6509813785) (lf 1143997876692172824) (lf 6509813785) (lf 6509813785)) (node (lf 96718788228421268288241712) (lf 7084369478396991160372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943819) (lf 1130512368188047382) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 116561319460892) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 116553870327836) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610195) (lf 14227767372) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 891820488761327684) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 94569275195436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 1130481580922486792) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1153052356893474926) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 9297870665461944008728) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 828747553117241358) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 9076861052532334362712) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 963857187447488540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 882795697320525860) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 94565516541980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277897) (lf 100062001217590) (lf 13356277897) (lf 13356277897)) (node (lf 70926084202601) (lf 1130531060959739942) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268778629) (lf 10603749406) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943850287122169894) (lf 139646433230876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834291348) (lf 917582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70927023792239) (lf 1062958374113345606) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 14228455508) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 1062934733338279944) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 8781397854696597929998) (lf 3359007) (lf 3359007))) (node (node (lf 972861642219094152) (lf 783709903281045528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980123837) (lf 7822284274044454305838) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 1130504671472320532) (lf 7986798663) (lf 7986798663)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 98962489376796) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302214667) (lf 105558351380544) (lf 5302214667) (lf 5302214667)) (node (lf 2007157) (lf 118757658394672) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862660497452) (lf 7895990176750040891422) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804116164759) (lf 138552827412566) (lf 135804116164759) (lf 135804116164759)) (node (lf 70927023743041) (lf 1098997066737025112) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 84022336846697872777953286) (lf 17046683715) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 810742496161595436) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 139652943757470) (lf 747682759690207244) (lf 139652943757470) (lf 139652943757470)) (node (lf 3391789) (lf 1153003976569258006) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 116559910174766) (lf 12953575583) (lf 12953575583)) (node (lf 1621357445551800420) (lf 1130538756333289492) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211609))) (node (node (node (lf 13221666949) (lf 89620801110044) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 105559559241756) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339945998) (lf 963875880890449984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826975031351) (lf 1130511270958104632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593105864873598982) (lf 107214061273134) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64325255864341) (lf 116558836432926) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311374647448) (lf 90170356359204) (lf 119311374647448) (lf 119311374647448)) (node (lf 3219847) (lf 1099008061853302892) (lf 3219847) (lf 3219847))) (node (node (lf 7895918115861830975622) (lf 1143997876691763224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 105564659515436) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1130534357749841932) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 1108015258624950320) (lf 3408183) (lf 3408183))) (node (node (lf 6510092317) (lf 963853890657894424) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 9297978767246163886132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930637) (lf 1062934734277804054) (lf 68727060930637) (lf 68727060930637)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 13087146012) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 639004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 786508) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 1044942876092203076) (lf 1007723) (lf 1007723))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 95668786692142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1130485978969063432) (lf 1826971) (lf 1826971)) (node (lf 3391755) (lf 1153055655428358260) (lf 3391755) (lf 3391755))) (node (node (lf 5972893717) (lf 864783497632940056) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 94565516967980) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 1130512367651176462) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 9076897092324469669996) (lf 3522881) (lf 3522881))) (node (node (lf 99517413531813) (lf 1134993975837704220) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 12080513076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69826572574767) (lf 1044925283906158628) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 819750793317302300) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638143175) (lf 116560447045686) (lf 15638143175) (lf 15638143175)) (node (lf 62129722695729) (lf 1130534359494672422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342651529) (lf 95668787241006) (lf 11342651529) (lf 11342651529)) (node (lf 131404458746023) (lf 16912449564) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 9298122900026426048596) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457101795695841518534718) (lf 1098987171132375110) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117110136283269) (lf 1597536) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1376368) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338127) (lf 1098963530357309448) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 9076861011850404134926) (lf 3178789) (lf 3178789))) (node (node (lf 237595) (lf 783709905562746904) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1130512368053829652) (lf 16577798375) (lf 16577798375)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 864780748853870616) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 100060658843676) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 12885524544) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576213) (lf 129752774836272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11610988683) (lf 94568939356204) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 98966650126366) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 138546787516512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889394241) (lf 1062977065811017832) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 118207768879251) (lf 774702701744455704) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 9297969755648862617644) (lf 101717107974313) (lf 101717107974313)) (node (lf 843877) (lf 1130504670935449612) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 8707691955289546227748) (lf 3359023) (lf 3359023))) (node (node (lf 855771350710796430) (lf 10201169944) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 1130494776001740822) (lf 15638257833) (lf 15638257833)) (lf 3440987))) (node (node (node (lf 1006706695) (lf 94568939094044) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 5235114012) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 12885688384) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 1044936279022436408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222791) (lf 107214061568046) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 1134993975838244894) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 138003205521435) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1108015258960576620) (lf 3416479) (lf 3416479))) (node (node (lf 7896026205551422750854) (lf 6641539518842936737816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 94565516804140) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 1130538755796418572) (lf 1990819) (lf 1990819)) (node (lf 3178809) (lf 1153056753127964720) (lf 3178809) (lf 3178809))) (node (node (lf 1297089473536049176) (lf 1134990677303492632) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441906360) (lf 864790090944610356) (lf 140750441906360) (lf 140750441906360)) (node (lf 110016382146554406048989228) (lf 1098963531296833558) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3228009))) (node (node (node (lf 13355901063) (lf 1597468) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 116555749425180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 16912449612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 1071964473856475204) (lf 2056427) (lf 2056427))) (node (node (lf 14161436819) (lf 1144019869408149568) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 12215189558) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 85221278351368) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 6124994647185017716744) (lf 3293453) (lf 3293453))) (node (node (lf 3825410057) (lf 11275534360) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 11543642156) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 1062934733740933134) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 125905424130181) (lf 116559507521564) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 864791189248278582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110620845065368920025317422) (lf 1153011674963247140) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 819749693805658140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 882796796832153638) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 145136138895364) (lf 864780749256523806) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941189316623) (lf 117655261069340) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 117655261069390) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852565098911132447113276) (lf 1130538759554515012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190509587) (lf 13087146062) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 1144019869743693888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 8781713103371979554824) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 7895981166252251250712) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 819750794927980590) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 1107970730014720014) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 1335435) (lf 89620398440472) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 95663954444316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1908953) (lf 100063075106870) (lf 1908953) (lf 1908953)) (node (lf 13577380161132323209264) (lf 1153059504457252902) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1006739467) (lf 13087604832) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 963862689837924382) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 138552693194836) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 1153059506604736582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 954862087049461892) (lf 138551552344176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 6715398563727063498796) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 1153059502443986952) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 8707691946493453205524) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 954858784151945262) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 1062934734143586324) (lf 16040911015) (lf 16040911015)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 89620398997528) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 12214255644) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 43435743043599) (lf 12885540928) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513849524) (lf 138004682096688) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 43433863536651) (lf 94568939651116) (lf 43433863536651) (lf 43433863536651)) (node (lf 12282388627) (lf 86868935409694) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 16912449648) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304291885248) (lf 1130537662458789992) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 118209782161559) (lf 83567984214040) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703145) (lf 100067101294636) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990885) (lf 972862741059141644) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 8781713119864653971494) (lf 3178801) (lf 3178801))) (node (node (lf 2080612377) (lf 83570400542744) (lf 2080612377) (lf 2080612377)) (node (lf 4362543153) (lf 11677859886) (lf 4362543153) (lf 4362543153)) (node (lf 16040960235) (lf 882790749182656534) (lf 16040960235) (lf 16040960235)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 107215269134364) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 622620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8929188018558074372242) (lf 139650862661696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1130537659237564472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1171593) (lf 98966986031156) (lf 1171593) (lf 1171593)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 698134917183275016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3383707) (lf 1108016358136594459) (lf 3383707) (lf 3383707))) (node (node (lf 1677910025) (lf 7895918115857467949080) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 94564443078700) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 747682759824424974) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 9076861042636729712710) (lf 3473723) (lf 3473723))) (node (node (lf 1400995) (lf 92369580179484) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 98962489589812) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 747687708499165220) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 954857684640038940) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630405) (lf 12214435894) (lf 1630405) (lf 1630405)) (node (lf 62129856946281) (lf 972868789379727398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342520455) (lf 107212987695134) (lf 11342520455) (lf 11342520455)) (node (lf 25841409253391) (lf 7516979228) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406036) (lf 786510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513899808129212) (lf 1130522267014070342) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83417800140907063963435012) (lf 14228676692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 1376334) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369933) (lf 1130522262853320712) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 9003074034455920082956) (lf 3473693) (lf 3473693))) (node (node (lf 101715094446217) (lf 9297933715856727310360) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 85222083657748) (lf 7047274535) (lf 7047274535)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 92369916723224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 819754091852234780) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874094915720) (lf 12214730806) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577880243) (lf 138001863180336) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 1376419) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 774706003769131038) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 1135024762163822678) (lf 135804250415303) (lf 135804250415303)) (node (lf 70927023841377) (lf 1130533263338471512) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 47830836371475) (lf 16912449603) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 783720899605282860) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 698140415009931276) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 9076861015148939018260) (lf 3309863) (lf 3309863))) (node (node (lf 4093878285) (lf 7896071238244798824472) (lf 4093878285) (lf 4093878285)) (node (lf 8523341855) (lf 7896161322331974303790) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 1098963531162615828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473751))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 105558351282204) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879339946054) (lf 116561118134336) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 138005219033136) (lf 2023543) (lf 2023543))) (node (node (lf 9961593097067773902854) (lf 1135001675037114412) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 29140480991253) (lf 10603839518) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441764505) (lf 85221547401228) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 1153059508886437992) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 83570400133144) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992488) (lf 7896071249239915102252) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990887) (lf 1062934733606715404) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 1108004263508508720) (lf 3391797) (lf 3391797))) (node (node (lf 6510092319) (lf 954846691403137048) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744825) (lf 819754093328646196) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943787) (lf 1130522263792844822) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 117660831105052) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 117653516173340) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 14362001484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 1130512371275055172) (lf 1024123) (lf 1024123))) (node (node (lf 1543675923) (lf 105564055797824) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 11544100908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 698139315229851656) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 1153059509289091182) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846103) (lf 9371657641756916432920) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 963864884700430380) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 9445804941206451241048) (lf 3375425) (lf 3375425))) (node (node (lf 10773348923200854310916) (lf 86867861291036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 12080382004) (lf 1613893) (lf 1613893)) (node (lf 138554371768492) (lf 891802896575283236) (lf 138554371768492) (lf 138554371768492)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 11543085084) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777863) (lf 12214452278) (lf 1777863) (lf 1777863)) (node (lf 62129856913457) (lf 1062940781927301158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11342520453) (lf 13087522846) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 917532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 16912449614) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634747998) (lf 1130533262130511942) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99516071190661) (lf 13087146080) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 14362673238) (lf 135802102669463) (lf 135802102669463)) (node (lf 16913244372) (lf 1130533257969762312) (lf 16913244372) (lf 16913244372)) (node (lf 3490079) (lf 9445480641351349747726) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850667656) (lf 7822203197156533583896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 7896071250339426730030) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 882790749048438804) (lf 7986798631) (lf 7986798631)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 878297595049787416) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 12080021532) (lf 128104447402121) (lf 128104447402121)) (node (lf 128656485138570) (lf 954868679756578880) (lf 128656485138570) (lf 128656485138570)) (node (lf 68727329169461) (lf 138003205521456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652997285959254020) (lf 878297596391964716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155863667154990) (lf 783713203023888414) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 135804116066455) (lf 139652339056726) (lf 135804116066455) (lf 135804116066455)) (node (lf 70927023611969) (lf 1130537661385048152) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84023517438318590189256710) (lf 17047249022) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405158271937331224) (lf 810742497369554988) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510338137) (lf 1130494775330652172) (lf 6510338137) (lf 6510338137)) (node (lf 3457325) (lf 9076861016248450646038) (lf 3457325) (lf 3457325))) (node (node (lf 2080563215) (lf 954846689524023320) (lf 2080563215) (lf 2080563215)) (node (lf 17114341567) (lf 963865984212058158) (lf 17114341567) (lf 17114341567)) (node (lf 197919140266084) (lf 1153059503249293332) (lf 197919140266084) (lf 197919140266084)) (lf 3277145))) (node (node (node (lf 13221798021) (lf 107212987154460) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 105560632983580) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339913230) (lf 117660629778496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13798732086116386390102) (lf 891813891691561016) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10671480971) (lf 95668451000366) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 137999849668635) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 1130537662727225452) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551489900690) (lf 756691609017630744) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007659) (lf 9298023798844391161900) (lf 1007659) (lf 1007659)) (node (lf 1925315) (lf 1098963530625744908) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 1153051255569743920) (lf 3424567) (lf 3424567))) (node (node (lf 6510092313) (lf 117657945423896) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 864790089736650804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930605) (lf 1130533258909286422) (lf 68727060930605) (lf 68727060930605)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 286748) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 138546787237916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 138546787385420) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072827) (lf 1130531062973005892) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 98967321411636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 738675560167014408) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1153059509691744372) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 92369177919512) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056347) (lf 11543511084) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 972862741193359374) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9445840980998586548332) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 94569274638364) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 138550545711156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856700463) (lf 1062939682415673380) (lf 62129856700463) (lf 62129856700463)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 864786790262095900) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777861) (lf 963870383332311094) (lf 1777861) (lf 1777861)) (node (lf 70926084186161) (lf 1130537658029604902) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1253513) (lf 98967321215011) (lf 1253513) (lf 1253513)) (node (lf 131403384938639) (lf 17046683676) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 9371909876321398472788) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304358953199) (lf 1130537660177088582) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 810731505810817156) (lf 917539) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 138549740404848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 1130537656016338952) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 9076870019049658892302) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 95667712540696) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 972862741596012564) (lf 15638257863) (lf 15638257863)) (lf 3440975))) (node (node (node (lf 2483200005) (lf 878307490654584856) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 100060793061404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285601153092) (lf 954868679756595264) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104664461525) (lf 138004547862576) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11610988677) (lf 107213927055404) (lf 11610988677) (lf 11610988677)) (node (lf 7717969971) (lf 100066161770526) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 139646433362016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084087873) (lf 1130533264412213352) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 87421443301511) (lf 783709901133414424) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 7084369473998944649260) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 882790748511567884) (lf 942181) (lf 942181)) (node (lf 3408175) (lf 9003074047650059616292) (lf 3408175) (lf 3408175))) (node (node (lf 999886538786652302) (lf 1134990677303197720) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 95665028595758) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 85222217875478) (lf 15638241449) (lf 15638241449)) (lf 3473755))) (node (node (node (lf 1543577607) (lf 107213926793244) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 116553870311452) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1135012667535917120) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 1130531062167699512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745353871) (lf 11677491246) (lf 11745353871) (lf 11745353871)) (node (lf 134702859493557) (lf 1144001175227203614) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007711) (lf 129752774959212) (lf 1007711) (lf 1007711)) (node (lf 3449251) (lf 1130538762238869612) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 11543347244) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 1153006726154289164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 9003074058645175894072) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 1143997876692451352) (lf 303139) (lf 303139)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 110016824868412175078228012) (lf 1130537656955863062) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260777))) (node (node (node (lf 13356032135) (lf 139651063988252) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 14227767324) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 17046683724) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 1130534361507938372) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 13087146060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 105564391178304) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 137997836484616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 1144006674530418712) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 139649520484396) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 1130533258372415502) (lf 15906676901) (lf 15906676901)) (lf 3260741)) (node (node (lf 99517413499013) (lf 1376284) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 91269867372582) (lf 140203773485231) (lf 140203773485231)) (lf 3277175))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 864785690750451740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 9371810780636921724982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139654017663150) (lf 1130511269750145062) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1188963496369373188) (lf 878307491057238046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060967) (lf 14362001436) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 14362001486) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 1153029267149291588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29139004497941) (lf 639043) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 11275075660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 891797947497889800) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 9076861008551869251592) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507029) (lf 774702705234247704) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 698140415546802196) (lf 7449944167) (lf 7449944167)) (lf 3227975))) (node (node (node (lf 1597579) (lf 107212584484888) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 95665028186140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1777801) (lf 12214599734) (lf 1777801) (lf 1777801)) (node (lf 7986913395) (lf 101165472088112) (lf 7986913395) (lf 7986913395))) (node (node (lf 80396297311661228071944203) (lf 11275206691) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 11275583518) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 139652204838996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9408965512754617893054) (lf 1044953871208480856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 954862087250813060) (lf 139648916504688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 7084333445201925619756) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604047) (lf 698136016963354636) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 8707836061681529323540) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 9297978751853001097240) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 963865983540903982) (lf 8523341879) (lf 8523341879)) (node (lf 16577781959) (lf 1130533258775068692) (lf 16577781959) (lf 16577781959)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 107212585041944) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1135007169977434140) (lf 1400875) (lf 1400875)) (node (lf 61029271330887) (lf 1144019866924728384) (lf 61029271330887) (lf 61029271330887)) (node (lf 1103514964915290292) (lf 134150821412912) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 43433863536647) (lf 107213927350316) (lf 43433863536647) (lf 43433863536647)) (node (lf 16308953267) (lf 10603823134) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 17046683760) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304291885248) (lf 1108013062084804712) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 100615985488019) (lf 83568118431768) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 864785691555921964) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 1130522263121756172) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 9076861025044543668262) (lf 3211569) (lf 3211569))) (node (node (lf 4362330141) (lf 10201186328) (lf 4362330141) (lf 4362330141)) (node (lf 70922862534705) (lf 138550143057966) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906726091) (lf 1130511268676403222) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 4764852231) (lf 13086851100) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 138546787221532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 117653516173388) (lf 1744981) (lf 1744981)) (node (lf 1144050110474928310) (lf 1130538758749208632) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1155209) (lf 963877534855512118) (lf 1155209) (lf 1155209)) (node (lf 134702859460773) (lf 94569274900524) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 1130480481410842632) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 1108016360619688046) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 711652311524687896) (lf 5972893719) (lf 5972893719)) (node (lf 1564827) (lf 11543363628) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 1130494775464869902) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 9445804931310846591046) (lf 3506491) (lf 3506491))) (node (node (lf 1466531) (lf 774706000279355420) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 98963563331636) (lf 1630403) (lf 1630403)) (node (lf 130307833233580) (lf 90170355744804) (lf 130307833233580) (lf 130307833233580)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 963864884028997660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564253893) (lf 954863182198456374) (lf 14564253893) (lf 14564253893)) (node (lf 70926084202605) (lf 1130522264866586662) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1122439) (lf 107212987826206) (lf 1122439) (lf 1122439)) (node (lf 34637770711055) (lf 786460) (lf 34637770711055) (lf 34637770711055)) (node (lf 9002984002601856041108) (lf 138546787385422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9335178535360133824700) (lf 1044943975603830854) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 83418980840614172431630340) (lf 117660831318102) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 963886879764824148) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 1044920334828765192) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 9076861010750892507148) (lf 3490077) (lf 3490077))) (node (node (lf 119309428007061) (lf 9371720692151699734552) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 864786791067549742) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 137998641790996) (lf 7449927751) (lf 7449927751)) (lf 3375437))) (node (node (node (lf 1089541) (lf 92369177829400) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 98961281417244) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 16309182643) (lf 108862053597232) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 1597608) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 774706004842872862) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 14362214486) (lf 119311441649815) (lf 119311441649815)) (node (lf 70927023841345) (lf 1071975468972752984) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 47832446984211) (lf 16913031292) (lf 47832446984211) (lf 47832446984211)) (node (lf 11511056563710617616408) (lf 95669054717996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14967038111) (lf 1130485979237498892) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 9445831925420820168724) (lf 3326247) (lf 3326247))) (node (node (lf 6241361933) (lf 864774698855563288) (lf 6241361933) (lf 6241361933)) (node (lf 12953575607) (lf 954858784957300782) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 1130537656821645332) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 954868679756480540) (lf 11611234443) (lf 11611234443)) (node (lf 12322848423038629232654) (lf 9371900858127027437632) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826975260759) (lf 140754333728816) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9961593105863866925062) (lf 1135014320024813612) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339638464533) (lf 1144001175227056158) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 137998641618964) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1071986464089030764) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 10200776728) (lf 118209782210711) (lf 118209782210711)) (node (lf 833265998702641304) (lf 864785692898099244) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1071986461069115440) (lf 3424565) (lf 3424565))) (node (node (lf 4362313753) (lf 116558433779736) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 819754093462863924) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 1044920335768289302) (lf 1941613) (lf 1941613)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 10939531292) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 6443089948) (lf 130304812884133) (lf 130304812884133)) (node (lf 51133264076869) (lf 1144031961552699468) (lf 51133264076869) (lf 51133264076869)) (node (lf 1040507) (lf 972885282054144068) (lf 1040507) (lf 1040507))) (node (node (lf 3422740499) (lf 107215269396544) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1135001675372658732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1130484879457419272) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1108019659154571380) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 774711505085366296) (lf 1677893641) (lf 1677893641)) (node (lf 2056371) (lf 117659287601196) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 9076861061328427384936) (lf 3408193) (lf 3408193))) (node (node (lf 10773348927598900822020) (lf 86868935032860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565911115702338) (lf 1135006070466150452) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 1135001672419213340) (lf 96218610196615) (lf 96218610196615)) (node (lf 1908935) (lf 7896161326730020814902) (lf 1908935) (lf 1908935)) (node (lf 70926084202545) (lf 1130533259983028262) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1122437) (lf 94569275613228) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 138546787516444) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 17046683726) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634616894) (lf 1071965573368102982) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117108257235077) (lf 1335392) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 1376352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1071941932593037320) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1152999578522746894) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850651272) (lf 7895990173451506008088) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091061) (lf 864786792409727022) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 1130511268542185492) (lf 6912794663) (lf 6912794663)) (lf 3539277))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1144013269854748700) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 963875879145537600) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936101522781798484) (lf 127553751547952) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9887797112474035109892) (lf 864785697394393132) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 783713204097630238) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9372081014206750490710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889525345) (lf 1108004265991782488) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 84023517546404981246148614) (lf 711652306021744664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937314840) (lf 810742498443296812) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8657838169) (lf 85221546786828) (lf 8657838169) (lf 8657838169)) (node (lf 3506477) (lf 9445804904922567524374) (lf 3506477) (lf 3506477))) (node (node (lf 86441664369572064459407374) (lf 963853888912982040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 963865985285799982) (lf 12819292335) (lf 12819292335)) (node (lf 197919610052710) (lf 738675561106538518) (lf 197919610052710) (lf 197919610052710)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 11275624476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 12885426204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644899552838074382) (lf 9371909865326282195008) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13798700558169410289718) (lf 1130512370469748792) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745222795) (lf 107214061289518) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 86868935573534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 10402881584) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 1108015258624950299) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 6346391613663047041048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 954857684640301100) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 1130537656284774412) (lf 1925283) (lf 1925283)) (node (lf 3473719) (lf 1153052355081388080) (lf 3473719) (lf 3473719))) (node (node (lf 1297071879068287000) (lf 10201333784) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922748) (lf 7822284277342989189172) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129722466349) (lf 1071941933532561430) (lf 62129722466349) (lf 62129722466349)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 1335324) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 139646433083420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 139646433230924) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089211) (lf 1062957274601717828) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954862088324022324) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 1153056754939986038) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 954855490180513816) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 1135001672419639340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 9445831974898843418734) (lf 3178821) (lf 3178821))) (node (node (lf 99517145063557) (lf 95668786282524) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295801989) (lf 139650057355316) (lf 14295801989) (lf 14295801989)) (node (lf 61030076637231) (lf 1071946881670430756) (lf 61030076637231) (lf 61030076637231)) (lf 3195253)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 95662746484764) (lf 127004935774343) (lf 127004935774343)) (node (lf 1908933) (lf 117659958689846) (lf 1908933) (lf 1908933)) (node (lf 70926084153393) (lf 1107976778201088038) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1384585) (lf 105564391891008) (lf 1384585) (lf 1384585)) (node (lf 855780147877691534) (lf 1144052852273938460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 14227865684) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304358887647) (lf 1107994370387132486) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 954846693886673028) (lf 1335408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 139649252049008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1107970729612066824) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 8707601874500905631764) (lf 3227941) (lf 3227941))) (node (node (lf 221203) (lf 9297942723055982067736) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 963865983540887598) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 1130522263658627092) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 107212584894488) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 954863182198259740) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052438445024641036) (lf 963875879145553984) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664330421) (lf 130849266073627) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 94567463469188) (lf 107213927071788) (lf 94567463469188) (lf 94567463469188)) (node (lf 12282405043) (lf 864777996316704798) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 16912449632) (lf 1777753) (lf 1777753)) (node (lf 141304359002305) (lf 1071984265065775208) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 100615985504407) (lf 810731499300290584) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719529) (lf 7896026213243641315372) (lf 106115288719529) (lf 106115288719529)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 9076861023945032040484) (lf 3457327) (lf 3457327))) (node (node (lf 999903581552459926) (lf 954846689524039704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 11677728814) (lf 17114325167) (lf 17114325167)) (node (lf 128108541542568) (lf 137998776008726) (lf 128108541542568) (lf 128108541542568)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 107214061027356) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 117653516156956) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1144019866924875840) (lf 14295916691) (lf 14295916691)) (node (lf 1144050111280365782) (lf 1062950677531951160) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 10604118046) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 130852286586990) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 1153059509154873452) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 711652309108768792) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1135001672419475500) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 698139315632504846) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 9076861034940148318264) (lf 3309881) (lf 3309881))) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 581699) (lf 98961281613876) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 1107970730551590934) (lf 139104127639725) (lf 139104127639725)) (lf 3309929))) (node (node (node (lf 1122313) (lf 92369916772382) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 1135023662652096540) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771141) (lf 116555749425230) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419804) (lf 1098986071620747332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 138551552344140) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 105564391342144) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 828747552714588168) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 5973155865) (lf 6420241640352802766872) (lf 5973155865) (lf 5973155865)) (node (lf 4362575901) (lf 7822230230848925761582) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 139649252048924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 7896071254737473241142) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203773452463) (lf 137999849750566) (lf 140203773452463) (lf 140203773452463)) (lf 3342711))))))
set_option maxRecDepth 524288 in
private def p28313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c839909d210f421c3c550bb8962055a3bcc8050ef241f285cc061211d42de0be80888fa720143e9853e844f078c11347f990061fe285ac48705c6191a859c023017d42c60ef805f207f165481f408b8b8a179a044c0890002022a857c313044d42b61ee803707e942ae2e286049fef06147fb50a984b2179a853c3c50669429631486870c81428e12a8376a05b40b43bc50a1806e41f284fc1df0b2a0c0c108509d83be165c10850058b3e401284dc3c7056940ce0ef816905f640cc0445099850a083a84bc3df03be165c108840705ee1254332509584fa037a849c78b210e083a848c04b2019423e1ef85930932101a846c3c10a6206fa845c7df0b6942267e28784a10f1f0c39650858ac216d2841c5b5202e1f5a840c287041d41fe2f285530c8141f61ee856d08e20fd283dc45d097541e6314857f0ab941de23983f4a0eb0c0c17a50738b2612942035071a0d20184837c7df20db021c7e1c7c30ddd04d603181b5026900f60ee803c85eb077c17a472b876a3e8237fc7fb0dfd1c1e00a801102a1192e008815286b7077c1079031010d0bd62c68069042104de09b872b0fd61c1a178c2f506b60bc20acc07d1f8505560ac801d02a9191607a811c8bdb192c2a286448bd317b42a185e8a0d7203c39ac7f30e691ce63ba8738a0d3162c2da506784920a52832c583040d418e314857f0c8508a61dc83bd045141862ad802ca0bf03d40a94f8d852a19bc7c650578ed61f82399d0570e6507b60ee803904c607b282ec0f50245416e07a80a90059416633b86750d89199e31486468cc7198c2a68666a0af202c40c40f9834603e427e50558b5208a2829c3b11fad4146410876986ae1dd43b4504f8612413640d875590021d52825c6610cbe0c6c25c5049862a12e2823c7850fef20143fb50458d3a1802821c1e5049e00b2812c061204941067c2834b023940fe17e8210a07b0ec41e8503b8b2e10161ef8404a0730f7c0368406a06f078c2d2855ca06b077c0b28303010240ce10890318c121b9a817c0850e3b1c74816c8050dd11f6e3ed87498ff61d22815c5b32053083c813c6090fad1d164018744a04b0f7c2029023810a40863c188030dcd407e126829e8f4f20043d34f8b8cda3e2a315c55d0cf218ac27e501d8b3216fa80dc39f079519fe281867e87e70f741f9501987be100a80bc8030f0540560ee81eca0270a7c302467f8cda19fa808c2170c0925260d48948807b0b3c2b3803d03dd1d6e2b285b486670ccc39288030eb5403e31f868aa01b03d408f500b885e140421f4f918a620f04352465d87723e4231ec6770a5a1974351463b8c7a18ec2ae50098716176434141bf834606fa369c50d0ba63e2a357c3b50d491a363558cc087b70f6c62f8c590d5631721edc3db197a1abc65d43db8d661ae466141278cea1a2c34686290af21572090c121002a049a11bc1e1008e1604170823704090f661ed835907b11b4600786d30da1172e2e58434896712cc27e440b80f6102a803cf870f89102e1f384b50b4e102a802c1e3062208cc11350038c2a40062c385b69fff159c0f6497d92e217e44be4fe58cae14f42da400b801600047f24ffd858e0dda7fdc2bf063d3fe6029848702451ed640187d68dab1b543da84c89fef03d40ab46a78cee1a9a3aec7eb0eb93fd61f281e100aa00b27f9c2db05ce0dda7f8c46709911ece00480010f651c0e40287029fdf36046bf84fc9fdb3fac3ec477f8f861dfa3d9c10f0f6613227f5c8050e393fa631486649fcf03d4391c05105d2048a36cc6d90e453f962b285b51f6a0fd27c7c7eb0f691e7e7c7879e9fc71e644034fe18cee08a42d285a90d4d3f7e2d482269fbb078c1144fdb81ea05427ecc113022e00b27ebc24d05493f561f3840a9fa70d2c7d24fd187ce16ac2054fcf83c616ac1144fcd8ef61be63fd86f89f970e4c1eb4fc98e621e6640b87988fcb1fec3f247b38f661c0a7e3c6750d193f1640287789f8716ac1134fc1801600042b485db07e61f943fd877a8f53205c3d44fbf8e161f1a36fc6df0f3d3ef640587328f5f1f343d746dd8dba1eaa7ddc77f0f861c827dcc3911f391ece40287b28d4319dc3504fb7801600042b283f30b6a3ed63bc88050fb13ece40a86229f6309341504faf8a9a154c3004fad8a82150c3004fab8b42198240ac815102e1fb23f8c6df0fe11b961c486e49f533e1c4034fa78cde149c2f886949f4b0e441e84fa386960f427d0c3471f053e7e0f281e706ed3e7612682789f2b19b47ca4f99873a3e62385c80b0e153e6e0f9839504e503e607c81be8e9b202c3a6480987d20fac27e47ef88b612a23b7c5d504c91b9628885d50d051b6e15f824d072a0dda26bcf890edd1356336838b0baa188c3f687ef0dca1b6c3cc88090d06135426b4353852a0d4c1844f9985720c227cbc34303293e5628886809f2704640cb4f91834604fc0df47d18e36182640187248c0f181c2a586088ee720841e586e38dc61dca3a1c6e30e851b3e36787d10a7d3e367c686989f1f1fcc40e4f8d903a1cfe3f9873e8e77205c39d41c1834607027c5c6230d061fbc7c4c80b10111c4e40b87128e2b207c3e687149f0f205c40a44d789ae114a7c2c3451f070e3c1e84f818a36147c56646e18dc21c3a7bfc5530a96068c0df8141027e19927bec0a1032d3dee15685f50c49) (q (ReplayFast.packedGroup 6 0xa142c690caa1f30f1487c4fbb8ae240547dd83f4a273167c2bb86db844e089410286db040544de2c18204a26b0e441e8836504f144ce2418122a21701041fa81ef08ce442a898c6e90dce3fac30481ef202a083c87e8383059a09241d186cd0ea60c22897c05f21f5402634e900887e300fc1f8505f853a16947ee427b81ea09ec82f4fe1853a3f8287cc16d06690586076816102651eee03590f88caf189c83e86570f761df2896c34107a1033e033909d0516033a7dac2550ab9034e7da85b681a3034c00380d0a2571f642d85129890e0fea893c54b0bc544967da85b0a2470ed41eb500f8b42403a7e6c569014a00ec13080b91f9a0fca890cfad203944762cc911ca23f11cc0b184c887e311cc1f8511d8ae616fa88dc1ad035e443a186c30d02ad432603490c8a2330b8c24451178b463f52096c12d0da1420e2c584050aca420a88ac3c121ef14c40e050f38b8a1f3282ac62920a943962b683f4a1a743f48438406a17b0ecc0dd508988e6424a2dcd089080d16de2dc853b0b6d425e3eb85b0838714c40e14def9bda37bc27e5093a06a159401f87d91f8a0fd283cc58b080941ce03290f2a097163410750358aca16ca815d08720c93ffe7ff85caa053158c2dc500f9f5e197a804cfaf20a93ffe3c6872f041d3f862d282249f3301b484b48178b52412a405c05d20690d6e02f835a8da719b436948058b1a40aa401c56121c920062c690288ffb163487b4229834608a23fdc58f21250cce02f83328dff01b437f47f383c63f823b7c38b0edd1fae02d90f28bb718442ed47d580be42623e6c3e520f11f2e03690bc8f870f7c83947b180da1ec23e0c1dd1ffd1efe33690088f7b19d480746858cda1a120f8c1dd03e107ae0ee81ea83df07740f741b1833606c21f7c3dd07dd0fc61ee83f08eeb0c9c7cc41b7833a06da109c1df0425082e0ef820a880f0f7c203420f83be083a106c1df04191a6e337869a8d2f19bc34b46958cde1a52372c66d0dc91a0633686808d0719b434146998cde1a62388c7750e211d963e6876481e71f3407947a18f9a1f2a3cac7cd0f411dae3e687948de31dac37846d78f861b5a3c5c7c30f151bee3e186fa8f271fcc3c9474f90021d3a3b1c80b0ec51b3640586cc8f23202c3c84767902e1d9a3ddc7eb0ff91c663fd87188def201437b400f9006003a29fc7d50a7d13963e084e48f731eec27247b78f7a13923b3c7b709c91d963df84e48ec71ee427243578ece0d5a380c76506ad1b363b1835681e71c04079400f8d9a003a36bc6d7001d41fe343857920fd427603390d2a0cb01b484e503b83c241920f6c56b03d9172e036903a87d30fa42e5511387623e92357c6770d5d03f60d280fc8c6319e4318425783ca095a351c6770d451a9633b86a4844b078c112443587d210d2103c1e1040d08160f0820484030784100420383c2080a111c1e304450fee1f283fa8d1719d434542c983ce0b22232c3eb08c907fe0f081fe837b068c0de41c38346070a0ddc1a303751a3e33a868e9f2b0e347ca4fdf80f23f7a802c079200918f61dd863c9f2319dc7c84fcf80fa3f3a201c58b07be420c2015111827200b2852c2cb0c8909ee06a802c842316340ef90a5042109de13b835d04f5443e2728357221e1efa883c03f20ed435e2c490a520e91ed62e285e28f07162c88387b520d11c960ef858b07be41a43eb88030e4a1e0c86b82108db70edc36d470f8e1e0d5c887c7cd0ecd443612c80b4a2170b2c091423180e208c43795109836a2552397c76b0e5d441e0ef83df0e4a1e0c108840705ee12540ab502983be400c1439028816f06a405b50558b424152815c1df050e18548154655a04e16ca29ec53d0ca944162e2855ca20700fc3ad8fb520ed1eae27287ab0951429681385b49fbf078c18d8fde8453078c11481baa0c7159483446f383c61bca3d2c80b0f49043e2bf90a50d0e119c83182cb021d41de1ee856520ed43e61ef90f89fa301f47e847e18b121f82880c47707eb0f741fa50ff8ac616d287ec1df042143260ef858d2191424e0ef90d30522424a82ac69d0cbd3f9603c81e3063641523ffc57921491f863f087ff1fc91bbe37787c30ebe429a87ac1e321e943ee0198177010d43e624d8406a1ef187c2db508183be42020acc1e3062605623d5c7ab10021eea87ac31102b143ce2c69098a1e315942c386150b6542d62b19068a15f18a42bf90b48de716a485740a788a6029c3cd880b0de543be2e29044a1db3ed483450eb8b8a43a634385e2a0af1bc482b85b2a1cf415c37850e58c3616ca871d02d010d1f8e40287e286670bf4199903e8dfb200c37e47e98ff61fa22edc2610ad210ec2ed413780c2057c0768136a1c31d1415950df8046037a09bc303094a04dc84e50cb83be432a86ec261087602e286dc00d02651d8640b876106ad4366239803f021d42660ef9098a1af04ac20346ff89361bfa86ac5730115434e2c7844b080943162a986048dff0f7c2cb86ff0f630bec84e44e98f06200c3d884c88927078c0ac448f891e13a4249478780da431237fd087080d033e06786ff0f0d43462df90cf8a861812866c59b0b7d432e10782b50e8b1d14392470590061c12864c2fb0421431e2418646a18b423c843903f83be40fa2edc5c30bb5430e3168376a183125433150bf8a9e154401650bd87be) (ReplayFast.packedGroup 6 0x3fe2172c05105ca1912114c0ab00863c1c78d805b1e6a46348a38229005e00d401b8f3f226e3d8a114c0431e0e3c6c02d8f5301563cd48c6914704523cfc8c58135003a0472114c0431e0e3c6c02d80850dd23f140558f35231a451c7b9856300a208142c18f6307ea119c1148122a28f3dcc2b182cb231e1ba47f5919103de451a8c8c0431e0e00d48a3cf3f228e25ea8c7c0431e0e02140448035228e3cfa8c6cf350156010c7838f1b00b645b479f80350ace463416582e303de3d7c390816920d9463678d8f53015645b479f918b045216bc0218123026a121c241807d0859462e0218f0700963c3c8c487211f8640ea8b6c0510b020ba41024229803a04d679a80ab00863c1c7b885a51e3608a40b291088157010c7838f531e363dc42d2805b01563d9403e916d1ec600dc04286e90dce3f147f587051faa125420a8f6b20ee41f47968f732316463407580f51e6a05ac09a518d8aca010c783803707ea119c3918f3f2312442c0258f0ea3173c6c0218f0701563d9403e8f710b4a016c8b68f63006e02143748fc51faa10547b590771e5a41f47b983e70b5e078c8c58f350276061412280e900a21604174802d0176081a8c5c0ab1eca010c20a8129032a04a48b68f631ee216940558f6500fa010c78380371e36016c7a980850dd23f0c3ef85b71fd608ac1a58f3f04521f040da82af158545b60558f75881a3d92055c0ab1ed645fc2c580431e0e3c6c02d8ed71db600dc04290250dd21b9c22284491f8a405c2038485a2d211f605780e88157162c0218f071e36016c8b68fc30fbe02ac3ad8f628157010c7838f1b00b645b47e187df01563d7c1158f3f0ace41a2055c0431e0e3d4c78d805b22da3f0c3ef90b51ee615fc2c586e7202e101c24a85af1ee23b7476c8325048a16dc02a861f1eea0fa4242847d231602ac27e869f0a66181c36483bd22263e14103518b808603a28b6c0431e0e02140448035030245b479f51898ace14d21f4c58300aa0fea055c0ab07d1461e04480b99f8602e28c2c58b006a431e2b391668b9b173412b4543806e021a264cf7100863c1c7ea8605092a154c2a190c71ed6060426484670c8d460e7e187df20d145d62b385870c2a033429a516b8b0e16d28afd08b207700c402d8084a00303d416f81229ee3457c7b78f7122d640ec7e187df1ee2457c8008f6ea1eb08ac87a503b80863c1c81d806122ea022281dc0431e0e40ec7879181806202128bfc41d1ec545f602e803122f71f7c8bccfc30109459e82b8084a0773dc48af8f6f0b0e010c783903b1e7e159c8b38f530c2a16cc8bbc7df1f860222845cfc32115459e8b391759eca010c783817d22e710547b55171808605bc783503ba0763cb47b8915f1ede010c7838f5302de02247e187df200545b61158f5ea07745b402691711ea6010c783805b1ee2457c7b785870c2a0a2c04286eb1f861d243ef82b3206a16cc12c8f630ac640ec1748f72a2e3459c7b280431e0e00dc8b7c40d1ec5459e7b8915f1ede161c0218f0700c245bc20290250f1600bc3ef9166a2df112c8b6c0e31e3545ae30a8f52a2d315948b05167a2be3dbc0218f07006a00dc0198f3f1ec63cb42c183fb22cb121c85a8f72a2bf457c8b1c41f1ec5457e7b884171eca163c0218f0700c23d4c76b8edb006e40940428443088e1ba43738fc51fd6182480b9081080e3d1c8af8f3f0ae214d48b0c3f507e6141c22d84410f261eda8afc59f045e15dc2df515d9e7e013489cc22f227142062c89080a2b7010c783802f006a00cc79f8f2d22b308e42bb915785be08128a8c2d122a1455602180851e0d454e2b883f2a2971644018914aa2a315bc0f7514f82fa021a8a6c4171ec9452e1489031810a40c4107514980863c1c0bb841b1ed544068808f72a28f010c783816902be3d7c16f8f2ca1b716ac112496f80621ee602d87b89293010c0b28f068fb7167c2df47b9a13a408404145358072097480a4289807e0b3c0f7423780d20bec87e4043884e010a0edc7a70f7106be2c082048197010406581ee80871064021416d85661f6c2db4167827603f2078c577040503be1d88f8480873d940218f3f008e3dac04f809d08423d8c07280e708523c6c7878f6f007602942b280ef040616047b990ed20f903be2c58f631e1e00ec0218f3f008e3dac12c80ef040a16047b9907d0eee1dec80b86f90f7602d479a81a90c8a3cb2077cf0f1ec6010c79f8f6b072a09e41b280f1046e0b7c7b98f2d091e11dc07740f19ea63d7c1e8817f078a25ca077c173129103367f5912a81973fac3ec906881731f7c2db40438842010a031c0630dfa1c1486d80ca80873d8c7b580431e5a11cc0208f531f7609748a340438086063405c404380863cd40f48f6b1ea6039c787827704ba059c04f896e8173010c79a8f63008215c41ee81dd1ed63d4c76b8edb1ebe05b407280e71e363c3c03180a5036a09741e290150e361c7c37e800f0df21c6406680cb01e203bc05a80b903b610bc1448281035e06b429a910e80873d8c021914781ce3c3a8a2c0410ae244ec16791438f021b640f740439ea6010c02085711ed6097480a87210efe44ec1fa8f2d08ce45060c1900c808707a47b58f53008a010c04a80931e5a3c3c13b825d02e625ba89fc25d1f750cde3ae8336a27b01b42cb9080a27711cc1fa50cb80ca))) (q (ReplayFast.packedGroup 6 0x158c37f400d821a1e0c7b8806310563d1c2cb83df00863c1c02f8033010e1ba437390170b96101c00682e11ee6158c838400d8a42010c78380331f8a03147b8806310563d1c02f80c10bde3b5c76d820500aa01347b18f0f0aca0fd4082845b001a1b42086c7831ee2018c4158f470b2e128c0218f0700be3b7476c822922723cb4019808706b61ba43738fc304fa3f143818609202e1f7c0629065080e0bdc24a90ff1ee6451c2b28f6300aa081410182cb05b60b9c08680231fe606e40ad410d80863c1c01980631dba3b6406f8ff5037203ac1bb810d04d206a4787514780863c1c3c1822922723cb401990709fe7004c0568ff3040944e6251806300863c1c8b680f51ee6158c838803700623d8c78780a91fe91e0e0218f070f0625260bd8f5e8f07010c783878305be05bc796478382ba252479a8783221745c479647838946010c7838f7100c620ac7a3805f00a203d4102855f0f05128e0218f0700c601cc79a816509451bfe2c18f63006e41c2251c0431e0e018c03b8f651e363dbc7b8882b1e8e165c1ef80731e6a017c06085ef1dae3b6c37f872d20ca022437486e7202e172c3dd84071ed6128c250812f22fe1b467e2805f03be00dc2b286d107ea0fcc2198fe18a0e114c3d8c6df0f6d1bfe0218f071f861e2c04387bb006e45fc7b542299ee2018c4158f471e6a010c783805f1ebe1ec40b486ff0e5a3dac7e18229010d3c6e2bb901d1ee120ae03a8fe0818716342da406380c63d1c0218f071e36016c0618f63006e02143738609221620aa894c2cb03dd442e0318f470b2e16347b29109882e3dba862c58d0eb525c62a986468187018c7a380431e0e3c6c02d8ed71db625c48628f6b08463dbc0618f3f051f00d4042828d8ace00d42c6805b0dd21b9c7f586090f8207bc3f5904b21fa0ae41c1828d051e1cc63b0873104c9030e06190c51ed612041f45101883e3dba862d0c5008642dc78350c580c63d1c0218f071e361b9c304841f1ede1fac7a950b38596429e0c7812092f31534862497180c63d1c0218f071e36107c7b7858d20761b9c30487d51ea520be019913a905742647a940c39e5a030c7b78f5300c63d1c0218f0700663c6c02d813520e5030e7a980431e0e00cc0318f471e36016c06191491eca165c242c7d5026b45e439640c39e36018c7a380431e0e00cc02d80810dd21b9c7e28609213214ec2cb8f6508363dac208913b1ec5018e0218f071e36016c7b880631ede030c7af915b200a08cc4ba8f351ee604d4796815f062e429c79f43178ade0b54040871d03dd04d60318f6f01863d7c14d81351e7d0a6e0289158826b018c7b780c31ebe456c0218f071e36016c8178f7100c63dbc0618f5f12ea3dcc2b790051e6a456c0218f07202a05940318f6f01863d7c11984851ea63dc44bc82ab12e20a6c0318f6f01863d7c8028f350466121478d81bb2211030e24280631ede010c7838f1b00b6030c79f803522aa1ba47e281351e6a05a420f83171ec60b2c16785711e5a20bc090413580863c1c0bd80631ede010c7838f5301863cfc01a8f1b00b645543748feb22a23dcc2ba8fc5090a0c5c1678f2d01ea20ac78781350a6920ae415804b1ec615c488549738a5e0702061c0631ede030c7b8448580c63dbc8b1815d00c63dbc0218f071e36016c7b8803712e63dcc2b684851ebe42cc79f80810dd23f147f581ef05aa3cb40c7907d1ed542ce11990a78aee4072242c0431e0e00dc7b891550dd23fac8a8848492e705740318f6f1e36429c1178f3f062e010c78380371e36016c7a9815d1ee2018c7b780830dd23fac853822f1e7e15c44ba8f5f0a6a3c3c80a8259059e3cb44b9804b003602fa853cf711ff315d480e49758aea08cc80e497380c63dbc76e8ed912e615c48ae49738596010c78380371e36016c0ae80631ede020c3748feb1f8a3b7476c83f508ce25cc7b5913b1e5a012c89c8f3f202a0964859812492e7018c44ec4251edd20be0218f07006e119c1fa482b809644a2242cf3f018715dc061431780863c1c02d803501021ba47f581ef026b15c48b140c3845e4072055c0532251018e0218f071e363d4c7b885a50156030c0ae80890dce1bb43ae8135044a089c13e82f700c63cd41728297a14e3d7a136c04b0249018e0da8062826b010c78380c302ba0224373901700fa01e47b28f350b161eec7b58135045300dc8bf41359e3601f47b2858b00863c1c02d80c302ba02243739017080a1114203852100f23cd43dd8f6b0dd23f1476b8edb083a12147b141059f8a010c7838031018a1bdc100820504b2015405a8f6307ba15941fa810b020a227436840c58abe160c2c091011ec5030e05580431e0e3dc42d28edd1db208a479681351e7e030c03c82e5044a089c7af829b052e0c5c0ba837700863d4c07483c5009a09b44b9838f03fd030e0218f071e36016c1148f2d0066021437480ab1ee23cd40af80ed105620bc3688975018603144aa8971053606ea09ac0431e0e3c6c02d8f5304523cb401980850dd23fac0558f710b4a159c01e81ef0f823d7c16582e51e6a057c4bc82ab12e20d3c110813485cb01e41888226845302ac0218f071ea63c6c7b885a500b63b7476c822900f203d4112822705360a5c188831706ee3d7c1728f3f006a159c8c580850dd23f147f5910b22a207bc7b18f730596) (q (ReplayFast.packedGroup 6 0xcbe21a84fc861f1e4c220430184e60be612885e285b715e432185530bc50a5e1d783391f050a0e02881fe84ff2abc05989ee84d3085414f424b8aee080211bc3af06820f520ebc1d7046e01b40358efa846f075c77f80691df9075e02e805f00c23cc20d6c05f0b2e05860439021080d04ce2b88534825b15dc023820281e7016c04040eb82ea0a24031c71d0111004e07a8187009644ca006c013083e0032021c597041d00367a980431e0e3d8c01b801300c604b47b2800d00ea01cc7a38f350b2e03ac37390170f7603ca075c0eb0026010c783808702d603ce2128f6a801b010c78380eb1ec600dc0068f3f0ae20b6c051d02f0a6900367b1812d1eca010c7838037002600340758f710b32018c117823922aa3d1c7af86e70dd6165c30490170e3208dc10790fd080e3cd413e827f05060bdc24a86051dba15540d9817b078a075c4a48495002600341178f4704723d7c30480eb0b2e43f417c82f7046e3cd40ef81e100863c1c01b83dd1dae3b6c0d481ad1e5a0d5c02880f502ae00b40c380a31ed6003c24b80f2825b105c00940eb8026010c78380612299004e0318f7100863c1c1878f3f0026017402f80611e6a3d1c7b290f5053a3f3c7af8f5305ee11bc37780888027004c7b28f6f00863c1c0758f2d081a09a47b140eb80263d940218f0701d63c3c018812d1f864552096cf6f02663d8c2b280131eca04b47b88063061e3cfc00687df0ebe16dc2da858d1e8e0a741158fcf1ea63d7c17b846f066a0ab44ce413380263dd2075d16f061e3cfc02881e107ce018c03b80a9005a03d479a8f6f00863c1c01b85650dfe1ba43768fc31f8a3e3c3ef80eb1ee642848b9412d9ede004c7b28f710b46018c03b8fd500863c1c0ae84cf1ed610347b180370aca021c37486ed1f863f147c787df20fa3dcc075c30f1e7e0ba47b78f710b46018c03b800d0b6a16347a3829d045613247af4013861e3cfc7b780431e0e004c01b80331ec63cb40968f6f0b16010c7838013006e3d8c0198f2d01d6101c3eb87df0c123f0c3c1808881d73dbc2c5878b0fbe03aa096d16507d103ae1878f3f1ede43fc7b9848707d1029e7e187df21fd004e0218f6f0b160f7c1878f3f001a018c7b891550dd21b9c3758fc30c12405c38287490fbe101c3c1801302521eec7b580a720963d1c03a829d04560a5c7a98f5f05ee43fc7b9858101d6064402882e9078a081c12c82b081d7018c09681b302c204cc79680eb049504b641880df12b2028c096429780ea417a125c4830e45029e1878f3f1ede455437390170b16182420387830dda1d7400680631ee2029c7a3807520be08ac17b82971ea5029e7b7858b22aa1b9c80b8407002612843048783080a14847e187df0dd61c641ef806301823dc42f78ed71db6077c83283a3060204c4097800f0866092c7a980a722362272053c433014d004e0318f6f0b1645543739017080e125479a860900263d1c83282f7209609f476e81b300e61bac38c8fc30fbe1e0c1978f5f1fee3cb47a98f1b05b70b6c7874f1b8352227276ec07321be056a44ecf6f03ae0ab42db432f8086003419282428027018c039830f1e7e3dbc8aa86e70c12162c80b84070f063f0c3ef86ed0eba1bac38c86e90dee00347b8905f053a08ac7a98f5f113a3cb41878f3f1ede162c87f8f730b020bdc0318073078a0cbc16580131293038c7874013878a06a40eb81b301be004c051910d040d22761878f3f1ede162c7e187df21fe3dcc02882e901ea460c2b28f63090e04923c1c495061e3cfc00680431e0e1e0c44e8f351dba08ac4a44edd808600347a3824320ca0bdc7fb910a913b00340218f0702d204ac7af906504563d1a3c1c06300ea01cc7a38f3502564192187cf6f061e3d9416d8f0f00863c1c0308f53094700d48179188861f07a400680631ee2010c2d180771faa128c78780a9048a090482f829d0e7a0c3c06f852f037d1cf682f829d029e037a37fc0431e0e0174043816b22e5128e7b78f7100c601dc0218f07006a07a40068f5323120914120872120be3f0c188808500ba3cd2237c06300ee3dc42d18fd500863c1c0c081691ed612bc79a42e783020222006c00d1ea5043614a873f0e0100360218f071ee2018c4158f4700be003479f8035010a1ba47f5810d05b63c3c29a91890ae23dbc2088f6285b7038c031410d85b63d940868f7100c620ac7a3859700863c1c0068f3f006a017c06085ef1dae3b6c04286e90dce3fac304901503de4194107838305720e8c12486cd0e7a0a54155918511390b6e7b58f65021a3dc4031882b1e8e010c783800d1e7e00d402f82db1ede460c04242db9ee2018c08680431e0e003479f882b1e8e3b5c76d841f1ec6165c01a805f204a021437486e71f8a3fac304901707e60fd480a81ef20ca083c203842f08b611bc1c182b907460924290910e821b003479f85710ace44047b1400d801a3d9420a810d1e5a45b47b980431e0e3dc4031882b1e8e017c0068f6505b63dbc2b1858d1ed616d43ec8fc5214245ba16dc05100863c1c208841b22b23d8c7b58f5f006e0604871907c821b00347b2810d1ec644240218f071ee2018c4158f4700be09a68b98229806643ec8169076821b3dd4006c00d1e363dba082c47721c9031624a82f721a500360218f070f0604340068f2d00a245b416f8f73040a) (ReplayFast.packedGroup 6 0x8d40d381a503c200b42a3820710b60d9c0d18883116e217211ac25f06be0dc413c81a506ce069c45a88c5046a0a840f188cb005908d646281a5034e22cc46688bf1d9e37d414380391c2a078c11a802c917f22cc0d381a301be06940d388c303c600b41f288be919b22cc0d381a31aa20a2c06f8d26918b23148c88d4c918b09741308df49187230c14582851c31230e27d84f309da13dc6b282871fdd22ee0d381a301bd22d61af837104f238ec45a8d369173037c6b4425f86be0dc413c825f1c7634dc44c88b59bce098c0d281a7117610ec71583e5005a078c210841f0482225a44ccd371c760d7c1b88279034a069c0f08ff510b600b471583e7087615a401d8e2f07e6027c3c08cfb0de241b242dc1a5034e22e212fc8b506be0dc413c8899034a069c42d825f04c234c40f0802d04c20f9c6a081a7034a097c6988ff51a7a34cc461806d0b2e039467280371181230e2aa854f06e20d9c80948c1834e068c06f827d206122e610181e10a8e00b242dc35f06e209e445a885b117522de7c281c71171216e0d2835f09da069c42d802d0a9e155442e88c70c02174c4678fc70d7e22e40e988c290b70d7c27685510aae216c46286010ba623347e386bf116e074c46048bb834a069c45d88bd005922fe0d188bf117a220c0648d6d0876349a45ac35f06e209e444c81a5034e353445a802d03c237d412e8897213239dc0f0841f0842090284cc35f06e209e470a81e11bea353412e889702661c6c30490991d26105c8cdc09f048142660d381a30b2e01b484c48b586be0dc413c88991c2a35342f781a703460f941f38e771d2600ec2cb806d116a37d412e8571202a466c38d48b59c2a0f9c749806d0b2e0f9473b803b0a8e069c0d18203040e22d475d823b1a260214373919b8c12426684c901d841e42546bd48b59c2a0f9c749806d0b2e0f9473b803b19ba0dc40cc83670aca40748cd877f0f160fd41f98405080e141c21b845b0a421d8c3cd845301820a1414f885f016622d28cdc72d20e6465e0728d7aa03b0f9473b83e71d2616bc70a806d0076344c12182df05c202146d28ed30dd23f140824899834a069c0f1802d07ca0f9c2a3901d1a9a39dc749803b113237d4101822d045e344c75d919580c2162c2b2908b010922661f28e770076097411ad1951d760f9473b857104ba00ec1f38e93113208d48cc8d12a32b0f9c74987c111321c8404f8fc31a2641b60308084a03b0f941f3919304be15ac45e91971a7a3504020901d232a352280ec4ed07ca097c45e91971a7a01041f38d410ad6151c1af88c70ba6233c3478975203a34e411a8425202a33946a2872100c2060483651978ad6151c1f383e5007210ec73591971ce6407411a8d0323330184051519784be0f9c1f28e6b0ad6465630d858b019a1f028c9c54707ce0f948c98261117a10ec6f58203045e39cc30d88c6a327069469e8d411a6215a4101822b045a08bc69c8ce51a9200dc030861b0b1616cc3ec87df1f8a3f0c1fa808708ce05740ba811f1a5122ce0d281a7116a22cc016519184be34c28bcc1a7034a3fd469e858703c6463c01683e70a8e3504101822d0b6633943ef803700c245e28c7c1a7034a3fd469e804700a2339469490930b6611dc3ef8d551f86160404481751a7208ac8c647bd8a260e5c3de44e9893213a4847518d85c208028c5c2150686090a8c1c3eb07ce12e28bfc57b0af212228b9c1e503c60a7a0a6c149029a00b28b8c51d0cde066c2828762a2df1174265848a854f0ba4153516584a60a928b1c5011f65053e1dc852f029e06fa8aec3b9027e06ea0dec52f028206f23d6c6df0f59456e2978141037d45661dc814b0375171e2e38434854f160410342a3854e0d9415147bf8a023bec3df515588b61d9a8a6c6a920353d662f68f58a29303040db514788d21d9a89cc5d522670abc7c1512d855e175c7c1511b877e1a92887c0e30549443635483d88e2b0ec47d1452b8a560eb4329871487ab0e3c1a383d4901b0aac12485d7016609923d3c7a71019442e2f99109875a14ac34c5101876a1afc1ea44c981920a5614a84c908a543961d88fa09fe70e2438286350e22204c7f9497192e2179a871c50d0d053f6e18880791fb53bf61558efca1bf0e3c3af471582621a6c38a81b6a1a71b343a98304a09b0b340d844db8882136c29c502184920aac1324ff38bb214343424fcf8a1a1efa7d9c42f08813e0e35983a10be2149c76e47a78f4e11ea7bac3a10d2d3cfe2938f3e9ee70ebc8964681870e18d43404f71867e0f427b2c0bd1ec93dbe29483ad1e7d3dae2f986989ecb02ec016430f815e0c3a7b1c1f304793d7e1e584d70d053d4e1ab843c9e8f413434b445f885e10f207ec45f01f93cfe2f886989e6b09cc2be82049e6307cc78d8f2d8d0e09d278dc1f305d93c3e1c8875e9e0f117425c474f8a221d3a77fc42f08a53bf62f98edc9df720443d085389dbb3ecc34c47838cde194c15c87829db70e4c3af4ed78a4e1d46217879e8e9f0ae41c3863502160b5c3a8874f0dc220340d88685015e173c13c49498bf21a623cfc6990f3e114a44ec5d9152d20c63b5881e8ecb1d9440f4783a0a21a6a3afc3b107ad1c8e32986968e330ae43b047058706141c05986ff821606c2377c34b07b11bb606e82a489931d0c3d1446f8f5e207a1abc76b1021)))) (q (q (ReplayFast.packedGroup 6 0x424c23984151d5507ae0d381a300c2162c0428fc301be23043ef8e1521e20a7476740099cee08d46fa85771b4a07ac37486e70e06182400484171d26080470a840f845e1f6a100c1a70346165c3ea901c801315dc004806100be01747498e151ba6167411782e50836080472f8eab059605d486c41eb83d60214755806108363a4a11ac1330e423f0c11a8ebb082e41b4749423582661c847e1903b010a45d46bd805f1d9e22ec14e8e14819b353402a88c50199057e02e815f010107ae0bb8088819b012468980551bea014c6d2802f07f20fdc06686e90dce3fac80b901503d646242b782cb1d763b4c20884231d263aac85c86470c523b62066c089010a05dc0308eab081e3a4a05cc22d012e08b405c8235019a10ec2ed40cd9166340c2b5841f081a343c683861b0b1603340f645db845a02e41af837104f208d413081a311a508d60178ce50092011c0228d3d118a34c469482350852352211ac7c10e421dfc83b84271a8902e6116802f0172176c6a087471a92186c2b088db046a3fac555c7d90b6d236e01781a5034e3fd40288d3d1a5210546a2907702ee22fe3c087e38de202223a3c0b90bb6105c6a045db817208b4017825f1a92018404286e91f8a3fac2ed8d310ad608d22edc1a5034e3fd40288d3d1a5215a441784251a8908d646290151a6103ce03081a70346037c14e85db1a6502e611a822d005e0d7c1b882790fc602e403080f304be35dc45d829d1c22176e2cb88c084bf018430d85610b16459a079c06107be098401780a501e6176c739805500a637cc6d081dd03da1c6c38f8721001e1be47e180b502020202079c61b0ac2162c82b903a817300bc05c82611d1e186c12f86e90e4e1d1c159827d117e014c6cc88bb1ae241cc0798e0902be05d42d28fdd1b9223361888e54917f39ac21d8b5a84bf158427d81a509e613b427b81a71f8a3fac0f68def1fea097c73540b984c2069c0d1840d017222fc06f829d119a10ec469ca09155607245ac48cd9ce622d4702474b9f861d2a45fc2611ada35dc21d861b16b502e62ed8e730c3602e481d48b580be163446047e3916a15ac29a87211f8608d4116802f034e068c20b80a32076018402f8d710fc6382245bc3c716a122d6130822d005e0d7c1b88279034a13b427b81a7116a22dc45f8ff500a215dc0fb8239119a2d7421d8e511c0a36540ba805f01021b9c304903f1d0618a4323842509152336276835f09ee1a3c24888cd166228245af8b570c6a042c6d648cd8876394473f8d9505a62cdc2e98b3a917f09841af837104f22d7421d841f1bd522de130823506be0dc413c8ff906be13b43478aef15d6174c57348b5846a1bdc3f3c1a703461f8e14e80de8def01fc07445db88763f3211ac371046a09f4116835f04f21bdc01787e70c22176c6728049008e34f44628d310ad20acc80a8feb0e8d176e308826105661d1c3f18feb0bb607b4459c8b300aa012467a48b39a06011c6f547e79aa2345c13080490fce39ea37bc37106ce08d4150827d045a00bc37b88c5116615ac80a871f0e920acc30d86111d7e354420b91991d2d1bde1b88367046a0a84116835f04f201440d381a51fea09f401786f7116e22d2383c3110e0d22de30881a7034a3fd404286e90dd63f143a482b304c234f46948569105e35148bc84251a9122d613e8d511cf6098421d8ae7045e3afc30d816c8def069c0d28ff5000e22d404486e90dd63f1437b8749116e354486e8e7a916f018430882b304c234f46948d410ad220bc20a8d44916b017403081a7034a3fd40d1815d116a22dc0a98151117e0c446cc81751ca922fe02e88b721ea22fc25781750302367245bc6110b8634b445b8dc4917f18442e18d391ca222de130843b1f8122d602e80611b523a5c6eb817521ea3982459c8c51a6237dc30882b30e8e1d2c3f18fc30bb637ac0298d89011222660d281a302ba05d40af8de91b6e220e1888150846b08d43f4485d81be03a23f4c8bb01d11ca602f9080846b08b411a8729118a1fa4698856b0c2200bc80a871f0e92039442e8d268fd308b4024835f06e209e411a87290c2223143f481ed0e3e1f943a485db10ba03946b6485d85160aca3f4c0491bd61f9e21d809515cd1ca66fb856b1aa200bc0f687211f861dfc394804900a6345c6d484fb09e613b427b81a7034605bc079874581be3fba394cd51005e39ec12fc43b07e508d6116835f06e209e40d281a71fea014411a8e7b1aa236a421d82610352282211ac1a7034a3fd41168051008e0d7c1b882790b86184412f87291a7a33946948569046a34cc11285850b3e463c6a4472984c21844575425f8c22014402381a7034a3fd4017825f04c21ca46818d950fce3814143859100be0acc3a2820e8fcf069c0d28ff5045608bc7288e7302ea161c8bb88028e5310ec2b485fb8bb61f9c3bf83f284bf18442e18051008e069c0d28ff51a7a33946948569046a34cc1178d490b0e463a11ac1a703460a1c2c8805f041e1c9c3948fc50fd220bc2fd8d4501be349c22584151a8108b61af837104f206941b381a704be08d40f081e91fea216c44c802d10ba08b413091931aa234cc1508611050e236a116c3e706e20d9c6a68ecf1cee3a4c11682a11c2a0a1c46980b310bd08b62c7803b045a08bc6898ebb00c2021430a90e7206921761af837104f2) (q (ReplayFast.packedGroup 6 0x38dc05380ed1a6e01240878e4b02c236f425f81a5034e33ec02e823102c600b2118c3e507ce10b2034cd3700c638dc02480a701da043c72581611b7a12fc0d284f309ee069c8c184b9005a078c6fe80690832058e0318e3703c637f42c681e11bce34dc01c8cfb118203a20b0c15d034a068c0c4831519f6056c0188495096a38bc2c5806102c1043e25f81a509e613dc0d381a30c9a043c0c481851b1a06a40b1815b096e0f9c01681e103c6090442b4163868627f2087ce37034a069c6de810f005a07840f18de71bfa159c86b410f82ba12fc1f283e71c5638bc216806b09d206342398d8c81db012405380631c6e001c37a81631bfa043c72582311b7a1bd407684808463392c0ae818919f6176c044410f8dea00bc0ae823119f6022408786e91c563fac2bd83f70db1058e37a802f02ba0c9466b81990b1a199c6de8189030a33ec6c6805f011208a47e18e2b0fbe015424091311bcd012605380631c6e06940d1804902a6054417b8311062a37f472581630dea0844240805f0fb233ec7e2842282c713dc25f84f3096e0f9c725858d092a06940d381a3005a07846f3856704221f84032872f1ad242541064049814e06940d38dbd0092058c1f286d5005a078c6fe4163897e069427684f7034e38ac37c8d8d091611cc0b18843108200b237cc1a509da13dc08f911902391b566de806900c638dc10480a7009206940d383e51fea00b46f385670daa05ac67d84130e4a38ba36ad19b105901266de80a700c638dc00380491bfa199e2c686f50b6a03b63ec87df1f8a3f0c2118cfb010705ac04440499b7a38dc0418049008a08c42118e2b1b1a392c3be847302c6127436a4083810638bc2d58e370dea00bc6de84bf09e613dc67d816b01da38ac08784bb1fa9043e379822b0112379c3748fc51fd641f41fa81ef1c8e119c16585790ccd03b60b5805d0dea00bc00b84f306ce01540298de71b1a03b487d86e91f861c0c7f587df03de0b5472384811c9618a4189810f0f9a19842e286a4810700bc6de8e370b161eec03587850f1a3f14378842319f605ac04144238092011471591071b190a9e20a8e32819b152c2f340b7834a068c2578152814f38cc21380631c6e029c37a80b7005e38cc67d8423010a0a9c0668e268deb15942b38e2b00aa379a066c6e91fd63f1401785db1c96033436c8e2b0dea01446c681051c8e18a417086468deb00bc6f38057216607ba36cc02f00aa014c6f38d8d03de0b2c16a86671c8d03367f58fc5005e119c1fa8e2b00aa379c06681ee8bb73f0c3ef84818b1216d223fc68706e20d7c83f85ed03fa09ca153cfc30fbe1ba47f582351c5615942da858b054d08d602a80531bce00f46c640b7814e00bc00b80191c66001c0d381a30abe15ec2be85791c56379c723823519f6015c23f84671fb20fd43c086f10db24544713808500be017405b447f99f6379c23f872103de454416590a71c4d11fe7e1808508470184153c4151c5d08d67238de71c560d7c276836d09ee01146c6849105e611dc16a809515ed029e71981a5034e108c0168547034e06947198423005a0f9c71780631c6e1074715842719f601842b28d370076029c23383f50f021bc404240a79c66018c71b841d1c56069c0d28423005a08d469b82a71c8e0f9c7178e33084e33ec030858b0076029c042442380c634dc1b8835f03c209cc0f081e3084e090444b81eb10ad0a9e71b841d1c560f9c71785651a6e00ec1b88647084e33ec2118e27115e41c47cd824502ea0a9c6c644238596159417080cb1bcd08d60d281a70ab24182066c48108fe363416a8e4680c734dc0d381a500c608d401685550206001c2b9837106be109406683e71c5e0f947158e33007615642148cfb00c216fc11c822f1c4e37f413187870dce392c30490171f31098e0c08086846b07841af837104e6155c00385730bcd08b644581c711d907c60f18dfd00da165c0d281a30c12405c3dd84071b7a12540ad82f720c907ae05988a0820706940d390be816b152c2f54063800e15cc1b8835f00c6171405a8cfb008e033613985e6816b018c2cc80070ae6005c00c85c50aba1094719841f1c56105c71780b50173018437486e71f8a405c850908f1c8e18a472540b79b7a3f6c6fe4063883e38ac2128e33085233ec01780070ae60dc41af806300a209cc6f38571016a1ba47e28feb21420fd40f78e4708ce0b2c4b840b5a16e38ca031c41f1c561094719842919f6390469b837106ce13b427b8d8d00ae122c23980b5045e37f41508063082e38ba05ac1a913f5018e03681a70346452c45c4009834a0d9c1b681a302a6056c0c5831e800f08b40048e3b1a6e001c715841d00c5020638e808080c7012467d80531b1a38cc0bb80551bce018c0f64007801234dc71d822d0ad210ec05a82631bce01446c6804719f600bc1f9877b0f021be437880b90106001c05b40b980a23634023816f19f502d60048d371c7610ec1af837104f22d72004c22d06be0dc413c80b91a9a033473b80091a26011c46281eb232e3a4c0238df50ae207740228da507ba00bc0528067035202d404986f50df624ec0078721020607c20f5c0b900121064689400981720d7c1b88279045a033473b8d4d005e08d46fa80511b4a002475d86f703d63a4c2ed84231d9d176e45d829d116a3852211c6150b0e) (ReplayFast.packedGroup 6 0x10e40798031034e06947fa857d00c202147e187df088e41a42b18e7f21d205b474344478106012421c80f300624652079c1a7034a3fd400385cf1a8a34f401b84471aa210540798d410b1601848118068888f00e40038615088d03ce01b841501e6350221cc0390106012400385cf06e20d7c13984390c2a12d46a28d311aa200d420a8d410b16018404286e7202e01a40798d3d0bb715ec04540f380c2162c6668199204a021429086e901e63f14693844522d112d601c8083009200c425a85db0b16018425180851be23f0c3ef841d0eb637aa25ac4b5007110e601c8083009210e401886450bb612d620a84b51be119162c58061084602146f88fc30fbe40d420e8dea8873351420a84388bb716bc27d84f309da13dc6f784a322ea017c02d805d1d2e38246b88dc91056417c18882448a7b39ac2118dea896b128c8ba805f00b63abc70687e71ae9111e22383e7034a069c0f0857d1fea00b469e802f00a234a425a808902be057405b8d2c896b1ba47e18fc50fbe041487890351aaa35442c4858d0b8a35646998629206d111e0d281a71a8210e42c580611fea34f401b917b206910e66988d41084701848c244138062159481a87d90fbe3f147e183f501120214233815d00c203b40b78d9882c31f7c7e1815b82de0222041c0830092105468540838072056c68b861506be0d9c0d180831a460f5c1e48ac114aa072462c40838072020c681856502b6345c683823519ee078c30a804902c21aa46728d0b199606640d1844708860b8c21c841313de2a340e58539129a1f1426784d10ece2a1422d8a7a882733941b881a506be069c05981a919da104c5b9891504e60144016441386be0d9c0d181d303a207245608967031e0f42171c1a314c62b140e48c7082c300e40ad8160846b01b440241619a2e185464940a5814a033e22580ce82b7001c0b080491a16339401c85c50b5e069c0d184151a0e162c0f88d1f046a056c06f90ab19d2169403387c3080e33c424a800882b7056c036806719ee0a74674415b834a0d7c1b381a30f86101c678849502a6056c0c58187231633fc67683d1078a06a44fc42358f0a1e2c7f587df231242d467a8d1b0afa43a20f8c5a121dd058600385c519ca020c681803b0aca0124685803906e20d7c2768d230c3e1054683858b206a1f643eb8fc51fd618241fa918908ce33d40f0857d0bce178c34581610b42049c31486471f3622aa0b0c58b09e60d9c35186010c0e169413e8cf700da083a041cce5007206940d38160809300e40d281a70092020c6728d0302c33fd467a91891fd61f640d381a51fea33d42b39069081a341a041c039000e020c69e81610b6e400c30f8e7b1d0e171485b86e7202e1fe40f88e6b0b463f548778601092a3a0c34885890a7a12020f8c58b217242d40348e831cfe125482a418d800e15f40f085c5034a13b41b684f7034e08c4216802d0b4601442ae90ef091611fc3184163897e05740c081771ca2365402886f882c300c43ec87df1fd63f0c8c48089010a37ac0c0816b00c2017c7288dc51cd643d470240838072001c1b881a506be069c7fa8273010634c42b3803502c21f643ef8feb1f8607bc04482cb02ba05ac0bb8d2d1a52014c3224161834e06947fa8d310ace41a42068d40810715ec0b1918902c23fac04187d902db187c2db4163834e06947fa857b02c63f0c3ef9003011637da0b1c031034a068c044808502ba06040b5805f1bd236dc4418de482c3159c8c48fed0901020e8c484a322ea1c84030805f1f86179c04185c51d2d012601c8049000d043e08785a50b42387a087cee70b523862041c0830b46169c773406980c2101a024c0690dd23f0c7e287df0b6e01243ad4069a16e01a2041c4bf09e613dc0d38fd50106387c25d8ee71ab21cf481d8d848107102c08790ef0106375a087c0831bc503b60d28051023d01a60348ce519fe03b42c285890b1a347c67b83130de63f74115827d19ea09748c4816d0e421dfc02440ed807615940d285b522061f646768fc51fd60fd483e813308ce346c67a82e300a20492034c565034a01a42da91030fb21f7c7e28feb1f860b9c6728ced007604cc1fa907d19ea119c68d8051014f0ba409240698b0a161c2c480a70dd21f6403482e70b6e171468f861f208a348a053c58d0b1606940d38fc51fd6441c02485b70fbe3f0c1738ce51a0e33dc676813303c633d402883e7005901a61738d16809316342c485870b0a15942d7861f009201a468b8d1f21de348a034c03721420fd423380691dc23bbc8778ef280d315e40348ee721d63bda034c5790c521ffc7758e2300c7171481b4049897e08c201cc0071a6e018c71b80a70092389c01c8cfb0062060404486e91f863f147f587df00d20f941f38e2b20c638ba034c0691c56159483e90c50eb612047238dfd0b0a161c72585790c52078c8828e4080d306940d38ff5046a379c016856703c616d42c68dfc8073018c71b80a7009234dc1b8835f00d207840f182731bce37f411f80390ace163442b85b5112e1f643eb80b31f8a07c41f98e2f082638aa034c0a70092389c1af836707a205fc0d281a7013a01a404b802c80d3068c4138829038e20f2024c0a700c638dc69b81a5034e0124076810f1c9605846de806902c606340508d8d0352215c01683e710da126c717416380c6))) (q (q (ReplayFast.packedGroup 6 0x17c080c135210102c61f381a5034e078c016805300a239cc6f981330e423f0c20a808902fa3a9a052c00f0092048468780091b4213b427b8415081a122c01c8d49081a39cc20a8ea708e602946f9817700623afc00380890dd21bac7e28749020a0fc476180b104b202cc2f48a7b0d0e0402058c1a7034a0f9c0f0802d1d7e00e405888bb1aee0a2c59481f515e102c675f8039000e09f4159861708fe3b2a052c031227d003e02481211a1e00e46a4803100123afc0038371034a0d7c1b381a71d1e0184052827d0542078c05883e51fea00b41398df300a609746d0800f083a3a9c87d81030dd63b1c1fb87490ffe0acc080c6171d9502c60f18ebf1d1e163c6878061006206940d38e73085a409404286e90dd63f147f58749026609fc6f986170be215f476580b11cb605ec1e2816304b217a42f386870aaa3b0c016810500a23682058c4f306ce08ac37980b10d4e36840d489fe8163069402882df031e0472052c0490242002475f80391a92069c0d180a501be35da007cda11be609740ee806107be00c41af836d1d860bcc2b782d5062e14d45988a0302021c6c058800e856b34cc70c8e09014a3592090c12101d1092e15088ba83e300c401b8d3c82430d7c1b8812104e6001c2b98009034e0dc41b381a301be103c150416381121d2c1584121800e15cc004837106ce179c2a581210b7e08cc15087e8826f068c5cc8ab7038e289a090c0070496069c0d285730bce15542ab802d005e107c09b800906e20d9c090840f00a20a84212841711760b8c15a86e90dce3f1480b82e503e2058c73742e59d363b8484e8d82856b021415a80611ca90b8e04486e91f8a0b8c69e81f11aa90b8e17181f11cf639ac4b78d6c85c73a6c770896f1b0507c608290a11b39048600384ed06be092c0d381a50ae6179c2aa8557005a00bc20f813700720db427b805705da1094244812102ba10940f88deb1be237e4044902d214107c6212841703e20ad43748feb22a239fc0998d548497069c0d280070ae6179c2aa8557005a00bc2a585e9083e04dc004803906e20d9c3438425082e03a445d827d0542103c0c681f1056a1bac12587491a6237dc6fd861704fd0ad6042808900c20604745424b8dd61d241258d511aba185c84d424b8dd61d243748feb04ba04cc1598e7b0c2e3a1a0f8cd391caa39446f480610ae2028a0c6c2330b7d04de0048ce5000e00e409b85e882a7112c20b8d06826f340c68b857306e20d9c27684f7026e103c67b82a1050e054c11c918d0536346c676849108ee2bc20a9c573081e33dc143818d0d0e054a0c6ccff06be0d9c69183d30c2e0f1c5cc415399fe078468184ed09ee346c0a9818d00a207dc676849108ee0b4c5bf418d8ae606940d3802d0aaa179a0a9c35f06da092c42d805105dd04de68b815319ea04dc12e81f1031a33fc1af83671a460f4c30b88b683e313cc27b82330de60b942128d1f19e212ec685849d15d1063667f8cf506be0db43438d1b05da0b4459c415399ea097468b837106ce068c67b82a1050e04cc5548a010e3e1d240e382b0826f33d42c2859f0b3a33dc683828700da04cc3e8820e8013001c00490d5000e00242ed8049007235246878e73006204dc6f981330ae21c847e180a32076017c6bb87e71c2104de2be808a81e718243ea8d768013001c024803906e20d7c13980f3031a352412c85c50afa00240d381a51fea00c40f08137085a16841f38fd50aba196430041379d4e15f40f085c509e60d9c1b684f71d8e040c74783e70b461574300863121d21a8a081c061204642e2004c031082a3a3c03081530b0a040c2d085a500a23b1c7088da1026e02146e786e70012405c24a806882a7105474780310b8a07c4763859300c206940d180850dce1bac80b87490c0a1f0c034827d1b9e1254158815303160f1472d41f1882a3a3c0f883c307923b2c34e86c883e30184018808521561bac13e8749056106362cc800706be0dc4139857d034e06940f085bf03ea00b40d1891b02db21ec0e4889481e700e4024800706be0dc4139857d034e06940f08d0f0b3203cc01681f50b7d03ce20b85990afa03cc67b8161845e16fa079cd070b3215f42df84251a160d7c1b3823919fe1e1c68f81f11a460f4c041c3c711ed012601c81a5034e012404184391fea03cc018816d02c206342c58061204a021437486e70dd63f1480b874900d203a42908199034e068c06080df04fa09fc30a8cdf1cf615941fa83f308b610dc7f0427f83460acc15a82e304b202cc13f81cd151905860b680830072012421c81a7034a3fd40f083e7005a014420a8d9d02c2104e75790f11cdd063601881a7034a3fd40d18e971cd643c42b287d90fbe3f147e183f501120214233815d00be01740768e091b9236640a88175119905b602481a7034a10e47fa816d088e020c01c80f30062001c209818d082a12d42c285a51c12017c46080851ae21b9c30487ea896b15942e2860521de3a7c2c4908b006240ec0428d7100be0a74704418d800e00e40248083087203cc0b68413034e06947fa85af0319104e0d381a51fea111c2e2857d03c213cc1b384131d160f9c2d1855d1faa180432c86a2882717142be84151d46187c20985850b1a1814704827d053a35c481d86eb0e9242a415944479cde1054735416d800e171404180390092) (ReplayFast.packedGroup 6 0x13b427b81a700a60b940168def00f2162c6db816b09361eec3c48f8f1fe20fea1f8c613194109fe2678fd484c3169485542018afa09c410140ed81da06a60d481c7039a21c20d4c1a910c903b60d180cb910e21540e9888c814f2e1c60885f9184502461af84ed0bd2179c2bc868a811f1684302404581ce023c0044007800e344c20c8e9308523aec24e8e77012237d42b890ed000e344c20c8e9308523aec2138eab093a39dc0488df50ae201040d283f52276119c6d28045024a0b2c0654007893a39dc0488df50ae2001c74980a71f861f7c076842520d23aea076c49d1cee02446fa85710082029c3748fc507ea119c37390171fd6001c749807f1d5610b485090b91da63b642ba86292252191a053c0071d26018424e8e77012237d40208084800f127473b80911bea010420a8eab000e453c0538da5012237d424e8e770ae201040d286e91f8a3fac1fa81ef08ce0b2c092826d04c1001e0538da507ce016402f8e1505ca012c00340a7812237d420a8eab093a39dc2b8804102ee22fc89d40918122004402680068123127473b80911d7610a421284171a263aac749803700c2029c076829b22da397c11781810402021a076c0911d7610a468984171d26018424e8e77006e10947558da501da08bc87d82019c76385437383f10c120802076c0911d76109475584171d2610a468980611b4a05dc24e8e7708e615dc27490cd1db1029e0488ebb0852344c20b8e9300c2127473b84251d563b4c85087810de2029c87d8da4814f109475584171d2610a4689849d1cee3b4c85087810de213dc276848900c200dc076815d010d02460f0849d1cee069427984ed09ee069c0538d13084e10647558e93088a3b4c2448471089203b40488183005a374c8c1827e8893029c68984271d561114769849d1cee11c427b84ed09121064749858b0aca07840d281a71b4a00fc89d8777202e1eec6e9806f121a00b2222c0a71a261064749858b084e3aac24e8e77088a440c6d24445834a45b417480a10239029e24e8e770aca07840d281a7006e111474983e7082a00b4755805900f608a46e98da502d6021c3748fc507ea428423380a71da511162c5849d1cee1594222915f015e1274030858b1cee00dc1ee8cdd033235ec0429025001238ec37486e71f8601cc03a8609202e1f7c6e98e1500d243c417a84a10a4204bc36844459a9a11140718d7a887309f421c4445893a39dc66e819900c200dc04290250dd21b9c22484451f8a405c8b08068893b0dc40d2835f034e107c206841d08423aec7498eab1a26162c24e8d4d009e02fc0718d7b1c7609d40be8ff501121b9c304901720e61eec70a80791ba512762108d13083a3aac25a8da502ee12746fa81a7034a3fd4018840d1d26018420f8ebb0b16021c3738609202e1eec6e9807300f235ec70a90731c7512d624e8df500aa10846898031081a3a4c030841f1d76069425a80871f861f7c85a8ed3090e029a25ac0550842344c20e8eab034a05740c0811d05be397a24ec4211a2600c424e8da500a610846898031093a369420f8ebb0ace103474984b51da642d43ec917d20e23fac6e9815d214a07ba25ac49d1b4a1084689841f1d76159c2068e93034a121c08f815d20e112762108d13083e3aec2b3840d1d261074755817720e111fe0da8aa28873182410743f180b2165c01c8dd300e612146bd43c98b2a202a191c0e704f10b960d281a703c601f401642e38ae20104817901484c30044003424b8ac216ca0f6ce971bae386401c8eae835b14441c6868281e301f486d40978012025c674807519ee01cc67881ad01e207b411c8cff05f6339467d824b1a2609841af837104f20db41b3831d01b62c945a182ad07a22cf20f6c00919f6025c6748075035a0d7c1b8824b04f201646898ce504c20b8c2cc80771a0e33dc2cb807319e20d9c67a856b03da1c6c38f86090fca083c832827d0606347c20f86050c0e340c2e0869d08760f5c2ee8d2316b61ae45a340f18012004467d809719d201d40d6835f06e2092c13c80591a26339413080771a0e33dc2cb807319e2068c55080f119ea07b438d8609202e4194098840685c733dc67d8d170c2207aa125c1ad0012025c67480771a0e01d467b859700e633c467d80590496345c2128d0b2102421c3dd424b835a002404b824b19d10ace8778126849717142cc80db0c0907ae14390e1210106b6004809719d201d467b8cfb19ca06b41438d1704fa343c0398cf100ee0dc41af81eb04f2344c130861b03462abc50981c916e507ae68385c50f9618142d08d1e835b33a403a8cf719f6343c03b8d070b2e01cc6788059041e1cb4304878b0fae036c0d687bb080e342c24a841d1a0640d4878861f1a2e402469141ad99e233dc68384f306ce0db427b8d1f064612f42528303170d025e06080e8807305ac24d81ac8013002404f800900720dc41af809703c209cc44b81eb04ba03940f18d3306ce45cc6938285113507ae42b81e103d634c204bc24b012e002213fc49b1215092e0d381a5005a068c4408859039222920d4c1c911dd058e6f282851ac504d66f290731be504861b88367049502c64238871038a2232052c4fb06e213cc1b384ed09ee069c0d182a10e8901260bd8088801f36740c08d908013012401c80090242352475f8d0f0062003c05280b11c22)) (q (ReplayFast.packedGroup 6 0x69c1f2804f017e09641388df3006a003c70881e305ca00b4747805900ea01e40428d771b9e1ba43738feb202e405484e87c30ade3afc763810f0bb5003e01a805f010a1ba43738feb0c12405429d87d501c635da001c12f00fe001c00183e7001e00bc01b803500660b942068052801f000c0978007001e00f40af8091000e0f9c1fe82e50fce013c025804d1ada36546f5805b088e02140bb86e9062e3fac09a8e7e807b04bc001800f07ce02dc172804f009601347158e7b0c2a00f205bc12f0006003c2068e0501c6017c0428e2b118602da048c007015e06640d3801100b201f403b80bf04e210346f5808519b238141468d6c801f000c097800706e20d9c0d383ed001e0244008805900ee0a7c22280bf04b209c404282e31bce058c05b4091801e000c09780070122057e1b88367088a038c14f4091801e15941f6800307ce04bc0488dfd00be056c0258d8d04520a9a0adc1a5034e00b405f81e104b2033e1718de68123038c461809100b6021405bc6e71f8618243ef904b093902466b280b700be2012007c12f00060f9c172804d009616ac03e8565000e003c0678d8d1b1243c46d485c50fce357c02d848105c636c412c90ef0121033e00183e705ca04bc025804d0aca003c0ad86e91f8a3fac0829107019e001c20a8df11d6604d63e0857904b2022a067c2a707da105420940b789f613cc27684f701c63fba007c01103461f643ef8fc51fd63f0c1fa8085011201740ae80cf1b0e1c1c05b800e819f033c44c403d834637ac6ca85671cf6161c2d987d90fbe3fac7e1803d0112057c728815d0e0e3712067c10903dd014e6f58d950afa0804138820705be090a001c12f000e000c2e2842303ba00bc01b80350066185c00381a7019e02fc1388deb1b1215ec1fd841d090e014c6fc8135204e42d20eec449000e069c2508061010a1ba47f580bf03ba09643e080ce83bb018404286e70c121ba47f58fc5000e171405784ed09ee069c05f825904e21f040ee81351bd6078c2d283e50af60fec20e85e300a618ec24644a1800e069c07180bf1ae20964138805b1bda021438e87c08893001c2e280bd009a012c02780af0346112437480850112018402f805d02ba39ac6cc8ded1c1237242b280eb0e0e3952224c0071fd611246ca8deb0ace07bc2f382d50af239fa224cfc5000e07746cc81051d3615e42f341dd8aca0f740cc80610b16021481286e7202e101c25186710ce6334c0ee86ce8847001c0d38e2f00c2029404286e91f8a3fac21180bf009e012c37a8e2b1b1a0fd408284671c8e41fc0484423800e096413887c11bcd02960d38448800704bc0d281a3014a078c250800308463a5c2c386150a7a43c42b287d90fbe3f147e183f5010a0224233805900ba05746e48151062239540ba90911b3114f600381a5034e39ac1f2804f005a185c02c90c68847001c0d380610b16409404286e90dce3f0c7e28feb202e1f7c20384230a7a15ac3e0863184b202fa251c5210aca128c1f9453d99be14840578199009e013473d8df70aca454c251c42f22c1108e0038615089643c421180cf009e013429e40cf81c6128a001c1e3000e06940d3802f000600dc01a856b0c2a185c06784a300ea00b41f2828f0a79185e27d84f309da13dc0d3828f1bdd15ae0d3828f1bed128e0d3828f1ac512860978007034e038c2b58449805e1282052c12f0892017c0528e2f1c821fec0718d68894300d46f3828f84e202fa0f5c05f002200bc46040a58892017c09780af033207ac66f828f002200bc02680851bee0a34052428f83d6337c02f80af000e06640d380bf01c609c46bf828f1bed07ae02f81a70c2a42040f5872d04b23f0c042802f017d11260978007034e37f47048e190c2a108c6f2843984e2013405f412f8012016422486f700ea01cc21c84a3025e37f46998e091b7200c42c580850dce3f0c80b87df0f76127420e8e0c825f002437b807508721124251807300b2163409781f1006200cc69b8d411a5a185c6a88d29046a40cc2b18d39215e3552097c58d001201cc02c80850dce3f0c30487df209604bc1438e2f1b7a409401c85f51c66107481a8e2a825f002402c858d010a1b9c30490fd202e1ba403a80730182066474b8dd719be07b41ef9025080e1484250812f083a1b4473d44a38012016471b8d491c223afc018810088731bdc00385c5001201cc03a844900b210e42518d411c12372401880850dce1824825907504fa023c74f44a38012016422486f700ea01cc00385c50872128c30b80db011d128e2c580070b8a030427983670062021481286e90dce3f0c30490170fbe18c46de8db90946412c6db827d011e181c6ef86a3216a40fc6ed8dc10d0e0b8416d46318b16101c29083df000e17142f781990f861eec25086312096419413e812f011e338c75b86d1083a3a0a318c5ef000e37f40878e1f1c1a43bc20e8e231c0a187c81a44399d1e35247088dcf0062165c3e580851d8e1b9c21c808e8c2f34b469987cb1ab10db6279836706da13dc31886870d4517762b283f28bb743cc76145c19ac642746fb456b9c5e35a471b8e410b0e14d62259024896b1644840820f052235a224ece111c3243c47024449801201dc37b44458b8a168c30242b5856a37f2100c04d040106362cf85730319014e2bd83e51be2078c27d81a509e6) (ReplayFast.packedGroup 6 0x69c68b828b02a6235c8a2802d009633b2040c06503c60164001804500fe33a40078d0b19f6025c68780811a2e0a2c30a85870122341c1f382e5081a012c681908919d902460d281a707fa112c46b802d0117013c216408180ca098400340658006011403f8ce9001e342c67d800719ee0a1403280810122341a040ccf7012e33ec206815f1a06345c04084171a1d02062b2880480b301140018097000e00440d380bf04e2008403f8ce919f60dc41b381a30102016468382e500f6105c14f8cf1048211fa02cc003008a01fc674800f1a160dc4279836709ee068c1fe8059053e01e410b8cf10972126c0da8aa480b3001c001804519f601fc674808100b2003c685808b00f233dc048c7fb0086345c39685c50f16023c8478d1e81170ff468584f309ee068c67884b9093606d4559408184fa0a2c1428d1704c233da03fc003008a038c04b4067869608f2007c415084e003a029c06d01e5003e21280031a0e343c2c58003012e02bc66580070332069c20e8d0301c633a4033803d017e09641388cf50082003c38d8721202e1dfc20284a3080d00f6001809701c633a42b2800719f60dc41af8367005e012c02680bd19da33d42f4803d1a3615e4343808b1a460f5c68b82a50c3e0a2c09b403d820a0b548a1400f808215c480a40038006105c0038003001e024420f808100a615cc735803d0012008400f8059010a1b9c30480a300ea38248408e970b8a1664300855d00fe178a051c4f3010213b427d84f7000e000c007841f1cd600f46a080530122002402c80850dd23fac0998def0dce18242b980a31d2e12d42078e08807b001c0d380e3017e35c4138805b007a37b2040c00f0006001c0408091806a00dc0d3841f03e20a3c6f5408180c2003c0018007034e0204048841f01c602fc12c8271010a1b9c80b85c105c635b484e8e7a814b08bc1004091800e000c2b985c50bc6000c2cc80070b8a0204007857306e20d9c0d380910c0a09f4071829f206e02fc03080850dd61d24029825905620f0c07640918b3217142ac855b0121020600380030ae60024010801f010217142cc855d0122029203fc5c506be13b403f40a58012001c0018081014601cc03a85730b32171403080850dd61d2437390170c12014c1b8835f0bca096413986050c0209f415880431b721f0c70f869d223a388c11c83c71c01028e2cc85c506e20d9c809911d0b32171480880088103018404286e7202e18240048053000e000c2b980a50102167c03c80b70a76163c6a880a302c2170205bc061010a1b9c80b9025080e02dc6eb849b084a3aba05bc44b1ac2109424d8d74814b018404286e7202e1824004807500e6029420380b7210236e4212849b1c1902de004807500e60ff421281ec814b163c2cb8e1881030ff415a88c30085014e003800f00a638bc03080030ae6069c20f8e2b084a020405f825904e2033a040ce33006e38bc03084f309ee002404281030dce02e47258609202e166c7cc85bf1bfa086c03c84b90cc9014e0018053083638ca029c05300ee35a41b383e7001e0b941b8829f1bfa017c001859d000e029469b914b01010296029807b1b7a05ac1b383e7001e0b941b88077053e37f402f80030b3a001c05280870dce182425a8081a1563902029c3e7001e0b946fe805f00060024208815b1c55003e040800f00a638ba007c0110012012c0408d8d009a379c0278e2b005e005c00c8007000615cc030800f1c4e06340848dfd1c8204843fd8d6881030044004804d0096013c017800306e20d9c029810f0b3e02dc0b182a5044a08cc075806103ba02040ba81e9010e003c37390170b8107a673d87b91ad902060088009009600bc6d480811abd07767308d6b0103163c29a400f801e05d404040eb9cd636646f68e550ae203aa0b1c01101c6002209ac1d3039a24da097c1c9128502de001810f0b3e006400385730b8a02dc81b410f821e014c00b8019000e000c2b98109002238240178e190242163c29a8d64821f014c0088003000e082402f810f0242230c09786e70c12420410785971d2d04be0178084821f005c00c8573021317142cc855d016f02dc2f140f38b2e3ffa05bc5c5002e0064048c35f09da180403fc2b306d9014e20b8002801f15c41444003825e000c71b800f1ce600dc0488e11016e3a3c029859700be02140f580f30dcd014e00180911c22017c0978e37001e39cc01b807f000e014c0428df30dd215f41008271040e3f1412182df05c236840828ec2816f000c0488e1100be04bc71b8007034e02dc0088053051e37ca05bc3e7000604bc0d281a7016e37cc0f0804d005902de09780910006384471b805f001e39cc01b80850dce18248408ebf0b461ba47f58fc500fe07a42b8805304820fd40f7804b1b4244ec084810b1d4e09fc49c4091800604bc71b800f1ce6068c04883e705ca012c0268da11be615c407580b71cb601746e7870702ba062c0448ea70dd23f1441740b7800604bc71b800f1ce602441f382e5009a37cc2b8804b1b4200dc04286e91f8a44ec20a8ea68123001c0d38e8f012210e46f9409180c2003c7398053009636842b88061006e001c0d1808501d61ba43738e5b1f8a3fac80b83f5020a44ec0f784671d863a9c16585790c8e18a476387c31b9e062c3834053801e39cc01ec1a70c620b8a007c007034a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc400185cf06be09e23c1c3a70f0509ee039827a8fa30e9c5c147cd8f9a21540e888288f9b07240e588268e3b1c744aa81d113c91f0e1d0839f073a2e323e0c9f103a225a238ec1c9039624e2292c5250e390a3e1c0828e8037006c00880be82cf04440b347b98352221c0e988548f3f074c56147898b561572176c36306b20bb23bdc1e10ef51dfe1f585590a9e198425b477b83ca09d23a8ce3119fa38e471680612105118e2e7800282cf118c0b3430b874e0c2a3a5c65318a90c2e7a3830a8e930dfc1be8a148e8f03ac5fe47458a0a140427f8a5c8e7b2b4c2608ad48e6732d42608ca68e630bf457d413583c204d2392c5490aae17aa0b3c2c102cd02d62a080b48e4707240e68a568e432b0c0e989f08e3f140c282850114cd1c7644281c910c514960e681d310a504d60f1823c825f04d4097813512ba07444f4413583aa04d2097c1cb025d0b1e1dd865b058d06de0db89d50982273a25acc5509823132134c4b504d106de26284c71931008e00d80228263149409881b68e374084399816a838b2a3c0e289d68e332ab40e289868e0f05ac7d481dc8e073ea434146d985721b6237fc5810c85192619f834505910c662c0864883ef0c640fb40a1814208f2316c52d223507de07b862c81330d240fb8099047918b631682c8816f3f1c2e780b68df7144c7e3450b870a142c37f46f9833606744f646f78a26122237ac77301d51bce29385f10ea117fe12485fe85230a447a146eb87021a0a315c5a70c551b6612483830d9914f630385ac8497092c63a8b770bae32ea125c53d0ba6092a29ec53d16e51b561cc83768da315f42f14645876a191234ec3571f650c2619483088d370e8c38c46858c5e118c164463b98b618ec61342c7858e0c7a27dc215076e3ec2095c3a709f6194c095904e8acf159c61346818a46149c6414673875e3dc227dc52309f519c6266848c86db0e1c0ee423f83c2078c11f429986da0a645e1436d86da2ef4333c5f117510db62f9836c8ccb1504301465987663e8a32ac12b0bb5191e1d9864587220f5a31dc32717d918a631486608c631c5458b46178b3a157214cc367197902b614c80ac8bff0e8c2f985230f0517f67c880a51efe023a182c2090609176e1d38653209e03aa04bc329184d01d68ae813f00ea025a2e6c2c506ed17061d38f3e8aff03dc164457b80aa44da2bac5750c8515c613c8275035f01340d7456f984e15ae66085678ca632aa2a9c3a11e7d07a62fe81e88a971694300426586fa09922a2c3970c7e144c347453d8bb231c229dc5530a96199229ac52d0d4d099e835826689f7194c34d44f38cf6428a276c7390fe9052e0a581470059139626f8079053d137e152829f0b4a089a261c1ed18b502b605685cc896b0bac2c082ee895b0994398873709c61dac22044a987461d82251c45309be12a2223c44718b5128633281ea893b169c330448787460eac615432187663e8203ac075064111fe27a84eb091511262938c40888f0c3466042258b320892222c5270f3d10e62a785550c01108e36083d8883717c4620441390261a12208c1bf00e60702207c8071f0e03aa112c59b0d4d01d62d4807504490fee2cd8660872b166c33285450b7d0db62fc8c8a86cf17d4648406f80de055a1a9c6cf212d07b60f68cbe84c714c41e08262862f14c47c880a5037e07042f7864d025203041a9430d8d6632e2172c3971e610b8e2f7864d03d50ad62938948809f013c24542b38cf609441bb42b1827a4442153c13901f90a3e7c48682851b133c0ca42898a62197213fc51509f909a632082ee84c71fcc03a90f684c31504867423386d60d741b8823284b30dac1ae82ec84af06fc07c8156849717545ac423b8a1a14445304229854208a415242339f3e3ed41bb421b873e086a114c075044d088e0f9824084370e745c440238046055a10bc071044507c6056825683df07f413b41ed8d7232e20f5c53107821a9a0f4c5ff0ab907762e990e283871dac39b41a7849a09d20ccc3ab1df904260798108816f1acc05b418d8b1a092a0c1c05f04c505ae1d58f6a819f146406741638ac612020b0c0610809057e1ca8f1a82b700fc89d415381ee0c32075c3a701d5010e0368042826f16048c641338a121a02096c3932201041601f8104824301ac3e140838afa020a055c57f0155043e11d812c821314c47c880a50cba168433240f38766456a076c397023218fc17740eb8a461c8a067c4c10fdd02e61db8268816f0e842f982ad1db9029629883c10d45028e217850709c9025e09f83b9063902461e081c2810701341388206810300dc2b290710b16159483480370fb21f5c7e2901707ea130c034407f80be412a032c565224a428202cc06f01ea060c0ab4045895a198a020c5a30c0100f634386c0801f1954107400380fe000c022837106ce019414f80411a1e003c68383e705ca103401e8d02801f000c022804100fe0d9c032917300b2003c04b83fd011606940d3823100590106003807f06e20d9c03282a50b8a45cc14f80590006011404b800f1a1633ec0d2835f034e15cc052841f21aa178c67a8d0304b201047dd847108e6346c67689750d0e012c67f8d2307a6020c016406580b201fc0078003008a025c00380650102167c05290ab0b3e08941198cff012e107c6818cf503c633a46858cfb034a) (q (ReplayFast.packedGroup 6 0x19ec33a861b0185020e029809f010634142c181010b1a19ec33a90850187178c68a4083a18a0402029c0390896040402986090fae030c10782fb031a1cb47e1805f230219ec33a882f0106058c6ab853d1da9020e08080530c121f5c061805f0072083c17d8805031a1cb47e191810f161fec24a8677097a167433185a10676220c0418d528b3b19ec33a800d0a7a356a25ec67b0cee18040628ee885f7418c716420f8202030c02986090fae00e4225820f216a3922107c0390202014c3968fc30c121f5c061844b00be46040c690b51aae0bec0418ed48187014c30487d7020200e4061844b097905be2b290ac818719e433a80c3041e05ba29ec57d04e217aa0b7c563081a3a72029c0390cf219d4107810102de12f43ef8fc300a6017c01c810102de12143ef8fc30fae405c84090730b1a43f417b807f04fa39f46b7853d20ea371c03985951cda1fec24a8ff7010a00cc6cb45958cf619dc446453d9cfa19ec33b88871d0912f641780c2890b163402f8e2d0aca112c72485b50aca1f643ef8fc51f8642b4082854308ce363c0ae805105be048c07a81651b7d112e33c8675041d05be08080390cf613e433c837509e213ac33a81e107ca160c0b7817d090a18ac7268163089512160be86790cea38c485a844b841e39220bec7df1f86022420e817d1c690bf6373901721821fea17dc5830cf619d417081f30bd63b52107c2e10dfd05be080907300be42040b787df1f864604105807f04fa214a105cd8101c6354a0b7c05f210222142c183e5020200e411c809f0cf613e433c837509e213ac33a81e1031a05bc2d0862b1da23a642f590b504461bfc771416f910a082c2d1816e8417221420685ac831b186c0c6416f910a01fc13e86770a79040601c8239013e078471c8d111c260bec10583e500aa22142c285a30b423a4476487cb1ba2083c39687d51af204040b7420f8f1642e420e8ea884170bec01c8239013e3444709805f1c7219ec1b983690cee39d401b820b053e35e430585850909082e01c8239013e344473a803705f6384c17e816f0e5a3f0c3ff416f80be19ec33b820b1d92165410790fd04fa182c2d18e9102de0c763c682ff8de21ffa0b7c7fb21723aa40c5816e85fb0bec01c8239013e3444709805f1ba2038c6a591810dce1824105909f1d91082e33d86790cee16847d5860b05ee09f410542fb807208e404f8d111c26017c71c8ec121021cb47e1804d1cea014e01b87fe809b384c02f8e391d8242043968fc32302352c026878b0b2207841f2841d081a3aa474885cb08961eec6bc8dd10202014a0b7c49500e619dc17b86531fee27840b78da2820301cc01880331a96416c6d140539c26017c71c81011d8100e601c809f048500e62dd81e10aee068417d82ff007219ec33c88850aba014c73680370cf219dc17e865f0cc212c40a284bd1d190bf67058ea121621cb47e18183084a3a32029c2fd00a60dbc1b4831f116a19dc49a8675125e248c35587871c49014e1b983690cee3934710831d0542014c77442fd8cf219dc32f8661092a12c40a282f705fa383c25ec18110990bf681587fa85f70bec17f809f03c234442bb82fd19f233f41b9836906de166c2cc831f1a420a8444c8d1885fb06846848cf90cf619e42ae82fd1a4203162cb806d0cf219dc32f80c50cc10bf667c836906de193417e831f11d5068633d867907ce185a0cfc19f034233540ef86d6894b03d40c3815687f706040ba8d9e8607158483842ff813e090c17f8e5703c215dc2dd8e291c0619ec1b9867906d219dc2ae831d0542398c029c2870606014a18ec67708710c0e47185f112450bfe33d867903c20f9c17d8e5d0aee185a17dc09f0b5e090a053c67b0cee010201cc36f06d20c7404f837309e213d412183fb007216642ce82a1097a029c7338e211c9a378477482fb112d029e1b4836f063a0c0c053837306d20a847188e0b11323a62053c37306d20a8433b88b31b76386c17f84a5014d22ce17e88b31bb22e2c1438dbe91670bf42528c1e86070dcc1b482a106de0c747148e031b86395c7318303094a22ca01cc1e106de0da418e809f048615dc1fd867b0cf222142ae8243084a00e245ac2fd11d51e1e1b083690cea19dc1e886c280730f9c1b78369063a1e1c6808e031b86396472b80391ca51e1e27884f507ce12f43c38dbb1c16383c710849905fe239a3c3c3e7116a37846e687871b9522d617d88ea807300dc01c43fb8cf219dc1fd48b3850e2e1a452c12f038b071456c48a18c26393a44cc2fd112f0a1c5c5488d8b46182a445c4191c61221e2d0860a910b19ec33c81e107ca160c2ae486d87ce19ec33c81e110da15742c285a30eb6400c73e48839da243c473c486d8afa160442d858d1c2e387430d902890b7200c87f8ed490a719dc3034053850e014a421c8411ae6359c11a8d809083405c30490731c364274705482f8aca158c740400f80da1634007482d806e15a41fa41af85c206ba414c0370b1641bc81a480b85ee182483247ff80be02123fdc597207117ee21d803b0bf51fe64dc89890166253232ac2b90ca91fd61a38fa107b21fbe1da86c08fd70e447b947e9855e0f2a3f3c32707951f96337824920a205aa3d3c1330c6a1e9a186c6b5061904c61d281308d03147434042a782260a9a11dc50304750ad61d582b48fc3) (ReplayFast.packedGroup 6 0x3f1485084151d5100c60228dc300ba00c42db4045808a16da069c67b09d619dc27a84150912040406981238c3618543008ed0820300dc72e8ec51d52040445f907c81a700dc0918e651cb2034c83e4123a30e04060ae905d07f5030e0248005001600e4115822f03c239b47298e751c5a004c2be8e790c3616dc3ef8fc3011302240c084151ce10126002800b007208ac117867b0cf207841f28583206e004c74c8e571d2238c430a841d1d1a16dc0c09176808b1f7c7e18048802719ec33c83e70f1100160058039045608bc04f867b0cf207846888d0907ce16ac442855d0abe15f42c08d15082a340468e8cfd0c3616dc3ee875d0fb23f1468283dd00fa16ac686907d000a00ec67380451a32161c00940458cf619dc300401399fa17bc2e187d30c4e34840098fdd1fca0bdc87c8cf280270dcc1b4910e801700e4115822f013e19ec33c836109e20da433b84f507fa004c6888d0119fa162c0058d0d008a1f5c80b80c31a0a0f942c18885206e08642d48d191a4212dc24c901907a20f140ed40c38072027c005822f07fa020e1f6842c808b41a42db855f0185002e01c822f013e004c688858b19fa19dc20e8d050aca002c3c587df100643fc2d98d151a3a187c01e8d24801700e4115836106d20f440f086790cf6011404f80390456004c1178d11097e1074682808319e6063469085650246002c2ae8cfd02023402005cd0520c61f743ae87d70aca162c67e8d0107be0d841b486750cee086410e85a51a320f441e2820d20f240640058fb7093e141c62386930ca6301419a833102e21e9a106c1db041a23e46038b9d0ca217dc367420d8ca617e45c141db98ae17e45ca412399fa340433d867906c20da433b84950806048c2ae821907a20f1481b8d19173617e4632412399fa34041b0836907a204061e288f6810700e4117809f002634442c5806b0242101c69084950105011601c822f013e004c688841d1a0a15942c58cfd07be15f42c081fb03f2345468e885b0fb23f140828cef008a101c24a810119e604840418d2082033f140828cef0fee04040c380f51a42048c31384670c6e0fbc1fa81638ba200143e940458b1601ac0058cf308ce061c82e4013807208bc009822b1cba018402288850b523b2420e8ea9030202d6274846707d1011601c822f002608ac0308e75006e02143739017008a3b2405a8ec10f0e38e472e836106d219dc1e98ecd078e1a4c63240b58cf619dc2a540458cf619e433b85a90106198424a821500d2163c3058ec0802700e433d86790b16004c1f28583206e0114029c67b0cea421402990030bc63b42029c67b0cea178c71e4045808a00e400988850b52087c10e858b0fae405c03484950fbe3f0c1738053011205740ab80f5083a0fea029c0530242107475c4053883a3732022c039002622142d4867b0cf2160c1f29037045638a47318e670c2a16dc3eb90172172107472c40138b16018401c822b002638a47298031206a187c0294031806e45ea009c0b50b16018401c822b0cd6004c01b8081006233840b1817500890636258808282c7392403088290c3e1e1c77a403180c219e433a858100620ba40b185430dd23f14320846702dd058e04080370b1601843358175199e011683190830fb21f5c7e2901702de1774034850708b611ec217852103b500c633c86750dfd004e05a8e81002605740c0817502d239c46cb8dc709063f9a009c58b0062004c03440318fc61e32009c495016a3a042c080391c5a162c03080451b8e040474290b91ce200c469f81630fbe3f0c04380331b2e0ba400941638cf619d4401853d1cf100c633c86770062022412f8fc31cf21f7c8018e7d0872018a080c6790cee16a418d8668808b125433c86770242011474240b58b1600e411580b521fe1f7c7e1808902f6394a05ac061006e45ec85a40838cf219dc02240538f0e39a2022c5a90cbd00e604f8039020201146ff8cf900a6381c0418e0b20c61f647e280450202027c67c80531c0e00e46ff80831c160204707844b1c3a04146c5805102de119c0c782df024603d46dd80610fbe3f0c0b2854281570144800408381061054707408387ce19ec27c837509e213ac0f080831c4218ac2be85811c2e387430d80d32141020e2b280370cf219d42c4848122061f646c58fc505be05bc83e846706323872029c04500a610347054053808a00e40808dff013e33e420e8e0f07fa22142c2805507ca078402980331b1602ac70e8563216a1f5c80b806921721eec24a8e211b7616840c2827b1085014e0228039020237fc04f8cf900c2221411c86790cea021412f8fc31c2e1f7c85a80b51c3a088c37f4045813e04042c68053007233f404187d70c12058c17b90170fb2112c68e8563008a34341068d091a3a0bdc1078d210c4e0f9c6868fc503be19ec33c84eb0cea13d40f0818d110a157468284890afa0f742388d150fa632942e883ee831b0bdc1078d210b4610240c6420f8cf219dc24e420d8cee01b484787fb21823482022c101013e014c01c858d19fa020c3eb860920e633ac0b180451a4241d4679820d1a1201b4021908104fa214c68c420d80e612bc88b818d99fa0dcc1b48677054234641438bc90ca62ee20b1c20d20ca09f41438d090b2a3462022c04505ee0c5417a8cf2808b19e433b80451f56342489e8d188187))) (q (q (ReplayFast.packedGroup 6 0x43fc3ec87d70fbe3f1430490171f8604140358d9f1a1a07fc03690c904221fec6e682f7092a0162021c03f007a00c400780050cea19dc21380430246021c0908e68810f158c2c586750cee43fc5918b210fb21f5c3ef8fc5202e031477c80871d11048e33a86771a4a04865918b21018b1aac58d40ab88861d9a043c0611f860f7c335805d00d600dc668818d033d010e0188786807b00f401fc1690062001409086a9008500f6018800506c20da433b803f0aca1584417821d1ca639e401e83d31d120f1c580403f8062003c33590690fb21f5c3ef8fc5202e3f0c091803f1cca3384740820d00d7162c01b90ad00ba01a40b083f308b6148421785070f5500fe018800522da00fc7298d97084e3414030803302ea021a01fc00522da160433c86750c82119c1fa816f007e00ec67780e71a5500c60078169089600c47628ef10b1620bc0358e1d01561f5c06285b30b423b8c06986131de902ae0358e1d00da162c33c8677202e101c24a865f0b423b8c11a8e4880630864225800f02d200c47648e850b1620bc2138d2101a63be40c385b10fb23f1408290ad1b66119c0c780ab02c9061e30f8e4c82cb3a142138d21006e112c0b48ec9105e37840b2842720e23482035c6790cee16a418986608063086422581690cf619e4275867709ea034c0eb84910426162c0c3865f0cc2125425882f7062601ac03682230ff6180c3c6827d006101ae7038d8b1b76041403585b8830f05a410c80d303ae13ac27a844b0922084c2d485a1030e381c6c58e251c3611dc1f841878b420864225816901a6075c27584f50922084c417858b0cee088c17b8663092a1fec3c2878b1f8a1f7c0c342238896034c832882f0b161c9c3048fc50fae061e0c385b10ffa184c72242138cee39d46d1810508ee1ddc3049017044616142d485a11c263b0403687fb0b9612541098662844719e433b865f0cc2125418987fb1c25075e0b4800501520b7c0c782830abe15042be834f062a0c4c0d081d7018a384a0ebc58b0cee19e432f849507fa075c203878b0fbe16c40628e170c32389210cc00f02d20ff4002867909e213ac33b84f51d5239c475c858b0896122475a82191b3e02a42a0865f2092198210cc3fd0cf213d433b84f1102e383c036810508ee1ddc30490170b961fec24a900f0cc63ac4109c2f7042617e42fa8ca283ff205c70741638aca189c2d887d91f8a1fdc0b783f507de18dc0b18d1482473ad4039c5810245010e71c8e5d06c20da433a86771d9a0f4c1e38b0515fe1ab4581400f81a605a400780431c7205a41078ebd0c3a07fa021c00f00e619ec33a80431d6239f410c86d11da108662b28593000a19d433b86190b621f643eb9017084e086468c40438b2619ec33b86070c0209f42d280430fae088c70385650b62187c6ff42238ffa0bea10ec5651c59010e3048043000a37fc30f8b1a84333f142c983df00d200dc58f8b1d114e0fcc32785d10fa5003e03981690cf619dc7668eed1d1215941078edf1c9e186c303860104fa16940078e24841f19ec33a86d080e701cc06981ff0c2a22820ffc0051635061e77a8e89020a36d2054c05122ad01ce0b480730a82034c33d86751d9a061c349860f043101ce0ff8073000a078433c867b0aba05a41fe80a9084e19dc45588b10c2a17c43a840a98cf619d405481878bc63af2054c187124501ce0b4857d00e602a430681878c1e04860698ecc815305a475e861301a63b7a039c16903fe16042be85470abe164c0f0820f1d7a39e476a85b10fb21f5c7e29017020a048484e8da71baa35f4028818701ea01cc01680a91a9e00ec1fa84672019083e2c0855f03fe05a400286750cee083c10c86930d823b3210cc677198d083e2e1859307be19dc2d887d7202e24743678627041e193c58f420f80d208362138d1c83ff164c326816907fa0f7c27884f51d5239c425b856503fe15f42c08ead1d6a18342e186270b621f6448e87d283ff159433d86790cea19dc0f0855d03fe178c75641ff8c1a170c4118929121e193c1a94169884a15dc1fe80050cf619e4278836909d619dc1b784f503c205a432684b7024612240ff8e711d6a08346cf829b16462c5445786530aba2bec2cf831e841b11dc58941ff800a05a427883fd084a13d432684b709322c520b4c42502d215dc002812303fe00dc8668eb91de242843ed878105fe38820ffc3fd0cf213c433b84f51d0a166c40b80c51c0d048e00286790cea45b409141fb9dc645b46d541f99b4e45b476a41db9d0a003421d8d5a82d310a40b441a186e60d8419141698aee0ff400284f109d613d468281691a3a16fc212859b0912343425b8d2108e2126464c41698aee001433c867522da1094091c47f0c81034e33a86770d810116002837306c207fc102857d04f100e60bb833280631cbc109400b83c215dc0d04005801600e4115822f000a00c472b8e91008a002c01880391c6208bc748867b0cee18542a58e9880bb01740b485428187392420a85b71c6a1de43ec403183c200e4009857d0b560014115822f006238e47148e3d008a012633d86770c1a1804722403183c200e400981f903f616042be85ab01860124002822b045e19ec33b80d303b6048c01841db807208bc115800503c2004c2be85810092030c2d581fb03f2034c01b8ec51ba2017404286e90203) (ReplayFast.packedGroup 6 0x1084000400f800a00042bd803105c2003c2068e56801f0014018916d000215ec1708d931a0200cc0bb8061001e02d4733400f800a00c48b680010af60b846c98033110a19dc00740419f2625ea007c5a91c06003c897403380620014000857b22da00f46cf82e11cb2108420f840d1a1a3aa4746820f07f600cc1818eac80630014000803d0062160c05484eb09ea12341f4403180020fa401e8001110a00142bd82cb08ce108420f840d0082340472e8e591cca395c2b180610062399c2d085a91cc6380c4008e288083000444280410b52168420f84210086013468840438002108444280410b52168420680050af60d841b782ef023216142c1804300a61f5c30480451c163a643948e30808b0dcc1b482a1000205f400088850b0a1f5c80b8061080a1f7c7e18609007a001442080452302082a022c6772102383c0c0897c8087342467e8d1919f201b440040418002103421080050af60d841b782ef023200f427884f5096e25ec58a817b1a42343424c8d08807b107400040318c4e423c8238638801f1b9c40582fc8003003c01885cf000200f402080451d2101060058d090342043a01ec0010062003c002803d1cda3a441ee85690aee010414d844b1b363a7408287770b7e16142cc859b0b3e3a647508e0b0b86189c0ef86ce8083003c002836906de395c020859b0b3e3a84705831f0e61010600785770062001433d86790cee07842ae8e31115618443008e98807b002c00080a71d8239d401b80310ad200141b983691c7217ec6a5803d0082443c07840419cba38e47608e130b220a1c1ad841503023aa201ec001001638e40538ec11cea112c0238ec51c26017c84081010e4d00060078001007a39b40538e7c807b000401880430082186c01e803100920106007800509d613d40208d09084e3a342db87d91f8a441c6cd916d1d3a12242388b10808319ec33b841900823462021c04300b6003c00286750cee2c7c58e80d3018a3a9202dc0310093003c30d8e308087000401880050086112c0538ee30092186c722404980b6386c2c6804880b7124c1898ee90b12012603284151d61010e20a83e7000200c4002867b0cf2078402185850b1a16242ae85810092186c5558fc50b6e1f7c7e1805b1cb2383c75c805d1fbe3732024c0370092030a021c03100863f143ec9084808700c42b0867b0cee010c30d85b30fbe3f0c02d80411d61016e85082e700f9010e1f3867b0cf207847228e350b4642842ae85811c91000601885610c1a161c000804300d601c47168cfd1c5200dc03985b31f8a1f7c7e184151c6a019488381831c9200140f0858122da016a03ec0051ca63964732910722da364a039c5870c1a1584895407180d6010c67e8047090a37fa035c00f1c61010e007888a8003010c20c80430b0e00c43068561000234142d987d70fbe18247e1806b1c0e011c0448e5280d70a1c03f4047800a13c427a85ab092601f487a83131faa105425d40018086161c018860d0ac2173c00285fb00d6011c67381af1a3a44941ee8587000a01c4238907d02c60004690880502b233e2038c4151a19011e2b085fb0bde173c002803721e21f643ef8fc51f86011c002837306c209e409b8d57020a34ac16f828280d700c42b085fb0086001487887d90fae1f7c7e286091f8601c40358ce71a7600dc02e85dd1a5e01cc13e828701e234d2039c07b006e161c01885cf000a078403f8d350b56124c0098fdf082a3f5417b858103b6351c24a86571aad01c687887d91f8a010c2c380310c1a001427584f5105a424c677916d16221054244406ba1e21f647e28043000a01ac20a8d0d220e11c4677916d1a3901ae00290f1006e17bc02187df1f86011a02dc0131b15011e1b9836901c61ffc04282a500b603c46b34043806215840078e6d0bf6350c87887df1f86039c684803701c6021402d8d728063003c018820f1d2900ee81687fe8063001433d867903c20f9c00580311cea3af4100857d1a96004c2ae8e390076384c2c285a31d820a1c021804588323442021c05f206100c633d8677008200c201ec41919f900c601881e11cf239f4716857d0026381c400805f08323412018c1e1006200f4441857d002621b201ec56522d63912018c031041e38f2018c7d91f8a00140188ed10402354c01d84151d62441c83e81fa80631f647e285870c2a105420c820f000a3ab468a910700ca07e2007c00f097e01cc018858b001e12fc0b483fd09d613d4244882f00863a042da87d7202e1eec6e3804508ea365c01e842c808b3a0425f84f509d61224002836106de10b401e8d97008e01147294047831205cc4bb40438062003c04084bf09ea13ac244858b008611c42398d1d1b5e00f43ad8ddd0fae405c3dd4043801e12fc27a84eb091200145894031801e12fc0b483fd000a13c427584f51cea010c2448ec508e210b40188047007a12e46e8849b161d011e72e8ec506c20dbc6d1804585de0b4c57b4043801e12fc039403f82f212643d984e8807b011c8a040318ada00f46d1815b0eee1df480b8f8f0062374424d911e8063011c002837309e20da401881891c26039407387fb0382011424a81550672229201ec00501520b7c2be81a1050500c6038831101ca137c10b400f801e00c401e803f008639c472c8eb919b6158c2c583fd0cf219ac278867709ea)) (q (ReplayFast.packedGroup 6 0x4740b8842b02fd05c60f08171106e0b3c1698f3c82ff0784793818102fe20da0c0cf251e560b4478f406783c60784033417d83ca079c1c8877b08c60dda0bcc3b307263e7a0bbc525045a21ba0bac17503aa0744431417590de073c47641738bc61dea0b7c09b026905a63648fc682cb0ae41844155877a03740dd40b181621a8a036c24d00d905461268fd700db0a7c7ce806d04e5052e135826f06ed01a62cb831d00d102c62d08fc70b8a02c207cc677078203e2003c0070295053600382b0824f001c1194063800e018a090c0070299040e0038fd881cb001c7b240d3800e410a066c007206d02c600381268157001c2ae402d800e00b2051c5090f4d028601a8102808f011c38c8a1080ff00d41e4407180e201fc5db85f1177501fe2fc85f5196101c66448ba70be63212037c36b06ba0baa036c0070afa018a02dc0150c95013600382c703d1012650885d71519011e02389e703a2255a023c1c9039624ea003c0070146246a019c0dd22b900ae291866f08b613fc29c87c51f0e1ea434b8695094e0d440554027877a1bb2010c06b02d500662978044800f23dc003854f0a8e01c41c88019076a19141e886bf0042011c88a81eb0a6206fc03f8027046216fc0718165047209da013c021003201c41c883b507a2001c0f58531037e0c540374021803201c41c883b507a2246c026834b01c90066010891b01420062010c071000e414c0ad80dd00b6013200cc91b00da0064058805b11be01c41c88f730066008401380df009203941a5802a809317cc2fa89088057153c2ac8661000e3c4c78e88b51e310066036807102de246c32380f300561aa436080cd0f8a14e425f812100921a1c0718018819b01c432386a911be00cc7c3879902d2248c4808909010317d477f406d82de01c448d806d0d52034c40f87a10a72246c3e680810a5e053c0a840339236237c01981b303920552019c0c1006601340b780711236191c02f86a901a6207c3d080810a7100ce0608895005701c41c88f730a9e151c01583b300be42f432c83d10066062c066401980e2151c00c913504ee0d2c1a3820482df246c282850110cd05a60b5816882db14c40734169856a24120b2c5550a8e178a0b1c3391ff5029e28e816a80b701c41c880070a9e016c1d8824d0e2a029c114405b80e2153c010805a82c33c5c1488f5682b70ec47d8415987221c520aac855019221a20a8c3e7097e0542073c6bf0d5d01c643d80e700e105463bf80808247054c1bb4121921a1304489410f87561f92073c8af1236001c07383b10e2a0d7415280dd02d904162ea819881cf041445786ef0136008400c80270d82011c0734105915e026c0108019004e0e4c38a865901cd040628180f19df600c2073c0bf10b9034e06981d110d221f415a885e81a7214441f82b51069028628e80a0819719dc36083d681873ea47e740a78682444a050c51b121102261c88658808b037402240878e064422005c35d06220a7a003c0070872246c005808710ca0744023883c810f011c04440078872001c1da8fcb01ce246c05380cb0186028425f80d30162021c29c87c7125e3e2401888ca80c30e4c8914007887219dc06180e70d3e1afc2aa85470bca1454404800700c2249446785d711fd039e05080cb09a20132069c0e7124a1adc49140c3887215542a780c301a5032e065843881a7034c48d84390cee15542a785470c0a0efc3dc80f1018a178a078c24d0a9e151c0158021003215641c8827906ee09d407183d1053e192436d40e78d6e24ba072c85903922202069c5550a9e0d7c1b880030b9e09d4302835f0346246c2a380190f7201348728715040903362df8230814315542a78601123615542a785470032009c06587cd0f720274066823107220e3c2df80bf040e18141a580e9053a0282066c5550a9e151c04e82310b7e1c5430240cb8aaa153c06140c5876a1afc7e540c38c0a02d606e91148163223c0e48872814f141427f886a8147074c43d408983aa074c41340878a36147c4444085877614c40df80a5062a0f62040c84d098a244a023c5550a9e14c41e091150cba06fc06e8605008d01be04e802b004201bc0a880e500bd01fe0158021062a42ea03ec3c122b501ce04e819680db01340398647104e01b44384073809a01cc42381cf0c8e23ba039c1d303a2191c41e4071909a074448d406d83aa2192035d0070a71019638880a280c3018447e85d9118d01862e985d51179017e1d9897280bb0ec480f405b8fd63f72029c3bd22b501363e680b080930f941f586f6808f153c2ac8141094101161de81c0808714447a981ac80831fc4310403b8aca00ec856403f839607244a6403d8b8a172415240398a820332019c18900dd00c61c585d50a061a0a009cfbf0a71003e1ec83d107261b02005c1a9019500162e286650bc5000610780430016003c0198005000215ec01882e122da00f4442867906c219d41b782690b0a0b2c33a8677162e2c8c59086ad00260fec020401399de34546928179210a41643ee83c3066d002e0008421001e00cc00280010af600c48b682cb0b060f9433d84f906ea13c427581e1007e011400580130c56368c6888e1300723b22022c41f1d2100fe00083e9001e00cc00280010af600c48b688850596119c20f8da31a2200fc76485a10b520132007c00f0087) (ReplayFast.packedGroup 6 0x3cd47dc428b87f20332106c541224d03361808276803b0ec41c8905300ba00747d78fad09e6033200ec3b1049a137c829801d041900b62308685056600b2141c2830d7a1aec662428398c21adc631427b98ca1ac4630427982064232137c51b085e113a134c50509fe293a0b0c24d02c1097e282850114c909761fb842c84b7094413c40d38a363bfa028c27904ee014406942278592153411342598bf22e6a11ac3a107561f420a1c1430469095e4f084c7194d08fe2179147087908d609d801e84672b8c35b8ade846318cc176422f875203240ab422d848209cc13b857305f1088e11189dd0d6e278a111c6ad0d62276a110c06f1e5a0bc210ec1f31f3609dc3438258843332bc3588cb481ef03dc14f4217a2fe179a109c5f520cd083e2f085df005908367d782c88417146c099408f8a76023a054c24d07223ee4139857d015215ec247420785b615c2100d06b0edd0246100809084072a2c15a8a6c8123024429f420181221b5a0ffc51b190d07ee28d8a6c83f3146c4e041638716058a0f0c51b1911076e35b8cae82130f0433a81a3072605b435f8109015a430c05241d78dca135c0b941a98bb23f3c0d0c35722c5055e2fc8ed681ef03dc03c815680ef169c03b418d818206f2048c879123207440e981c90a0a066c1f183e111ea224c42580f31222241c28c8091126602d4846911511ba04a406081a90d7e248449685f50cda1ec40eb4091812221e448c8505033606840c688e900662372048c91910f20f8c1f081e10bde024449991710f36075c483409181220ed40ed839303d31aa41eb41e183b602440f0816d123221e40e4889283c324cc0f0891883b724640ed892c812323d448c81d310f101de7ea840b00ee02420d4c52107c60f7c1f080a51f2219342f781a90955079e1c986bf0d1507961dd865b0d4d078e05990208387070c81041e18d6224820efc51b0f7d076e35b892083af0f7c1f0851b089906ee15381c1024206ea0e0c0d901aa007a0dcc7c70a7106be06c91588357092414a41a98f5a115a0d2c28f1031063633783e307c206320d0c66f07c60f84291876501d5067e15683810d7217d4369418f875611120c6c2b50a4e1d920c3c5f10889060e04e8192830303fc0cb417f8ba606b2021c5d3008505f62978f0682f30f6c0bc86bb0d6a33220bcc3db18c61ab463241778c4a2054884417597da327c31a8cbe82e70df43f4416f827e45740c880d501b203920a6c5ef0c59016e0f583bb0a6a016a093c0dd05450106020880e80130024093406180120182026c0090099001e0048006824300240a6410380120482072c009020502ae00480e4805b0024055401f801200b2000c0010405005e1d58f8c801305bc00f8017001223ca00fc16f11e600241c8801e82df060443b41638baa140c7c541338a063bec0994161877a00d20a8c5a5053a42aa0a5c0150022055a093c3b7049a0a7c11086750732049c07281a50b99049e1cc8675076e09343f08ffd02a1041e25f848c800300040a540f98a6203e2073c3290ca9029e35880a681c30ebc0b140df8d66154a033c36500cd00c635b803081970e8c18b40b18822095a050c3830bfd01fe291878280cf0dcc09340618a5a0e4c1da86bf0162039a00bc39902fe07940f38017006b19d436a401f8aae15240b94017803e005c1e08176803f005c364801f002e019a012c2ad0bea3d5a00fc8ad00c2007c03f81070aae15441e086031eae156c1dc86611eb6078c7a181e11e72026c781803507923ccc0dc802480ff005c0bb401f802e007c44f88a910ae0ab40e3889b020e21fa00fc061002e05bc04d8343003e041c0bb401f83c6078412085510aae156c0f08605003e109420b8177078219840128f411e123de47b680a11ecd00960f180cb01c1007e2ab85510c0a007c2ad802501be0f040dc866100fe060c07082ad030e249a070c8d911aa17c4470407f83c607847a08f491e123cdc03f8f7880cf05840ba883a802f03840bc817d079a005c033417d8cea05f400440e1915a05e437780e0830f17e44814061923e245c0c386a90d6223cc0308930830f247c35e8916830723c446885f311f505e60d1867502f106060e9891682ff118c3bd41718bea0a520b0c175104a074c422410783c607941de8106826b147434c40e181c2224208ec5f9019214aa070c8490396245a065c5ef02c20a2c1438f1480531c3c382400980120ecc48b8891039221da004c0090cea0d840654017813e04d2004c029002e009400f81e503ce0e4c1bb80bf0011019e42b887f0392228a014c8c9005224ac2ea891e805300a407080671159041e06e829e805310a401440e1922e21240e88876805322b40018f9f071e04741e783c3002e00a404d833f208205fc2a4855703c22324070884910ee041c2f58f1e81c3155c2a48017004a038416a817104ba17ac05f8f0a82e31c9479140e18a92156c32180031f3e0de42ab80e10bca3d42070c5490ab6190c0f181e504b609740b880e1053e060c1668181104a213c41c8833033606ac33683a30ed2104a0c1cf2f1e523c84788861f21950606083887682e3155c2a485e51e1904762ab8549002e00a42ad81e102e222b411f809b0bca15d408e8f5d1e763c9416a817f90c220dc0e888e482e305c411f88ac82e3155c2a4855b0bca15d404e80170052)))) (q (q (ReplayFast.packedGroup 6 0x1b60aa83bd01ba04e409e806c8197032c05a8ad904cb071c54740cb93ae2a3c13280cb038e2b645f68531222a42341e0841101aa04e408880ab00de2c5a065cbbf059618ec1bf82ad038e2b646468c2700fa445465580c10a4202043ce87a30eaa1b8c3a1914d019509964eb82890437071c56c41ab9972275c64681ab151e071c66080b515b1070e04d80e8835710bc0d58bc316f20df42eb8a930a1e02cc0e18440835710bc1b9853100fa445432e80c101aa086c0d58b7506fe143c0cd911501820f0403e8531034610bc33a80b3055e175c7d9878f0f2e1e4c3cc8739204209945da83550a420d743db8eff175e11642f7851309fa07ac7bf843483572a0c5088a250a420abc2fa81aa86e72dd45df822315b104460888115003d01be0f9834900dd0dc61b2836306920b921b7c65313490da61558f4e86c3103c7e7435f871a148c113435d8a424552064c5f3085e0322174c52f05d101960cd870508b60192064c0c90889088e294822286b703dc01a435787321a3c2a28570831f10bc0c743518a1a0942048c3ff08020242166c1a705990c7e129801e859b074453241a783aa0b3401f81a706a20d5c18f86a90247191c0914357834e07441a9c35315390d460d3833783a20cd654a86b7153508462b0821082db0ab450941238a620f04208908d222a068c33b839302da04b40568122834f069c01f81d10a020c7c05a911501822a1c28c84c50a7214643e28799152a28a4199c08114e50cbe052808f811e3e4217fc0eb1829069e0d381d11539069e0d384c503a20bfa191c22b14790bfe28c8501152a14e43e287c71f0e1e64539822b8cde10bc2f88fa71e7e113424f83510ec5069e01f82fe80c703741d98391049a444c829805d062e3ebc7d680630456069a18cc74b180500ae329802a862f03742728154861303ac1848a1a861b28a40358309856a29ca17fc1d1150d0bf65cd8c65056a311217cc2b518290bc62fc8a7283c314640f042d185f230ea152c9b10d7a2762036cfd701560e647d7806c8523458c64b403f846214bc022803e84b707344d84047808e2b92116cedb03c507f65be86b116f5078e18b83188343035c06d801e82e309ec18686bd198d058e2fa82ab02c500fe01f8a6503a226ea08dc51b085e05c201fc1a105ce00fc11880c5054a046c17e899b133e264c49e82f112fe174c19b41a185ce00fc06282e7007e08c40a7805f0182046c0fe81850342276c4d389c9049e26320d0c1a10ba608b41c5803105be203c2fa873503c6251a116c93b130208b40bf41a193120bfc3fc89c50bb206820fec1d103fa2a5c5238a75142e093e1d1851b085e17d4168422d8bea0c2440341fd94e62a5450a85f50d6e0b7a08dc05f076a14b40df81490382053c20887f30722191413c822d053a07f413980cd04ee0dac12785410af20bcc12d811b052108b604a81f50459095e7c2897a84630c7c19940f581ea1cdc810403f807e26ec0e88a65007f00fc11889a103a228aa118c03f05ce08c43588257029e017c060832f13220c8c4c9432f80be03040a786b103a2286c50f8323874e1bca12bc03f04ae25640e4893c854f1ac47b7883122c5095e0e5803f157108c64cd81d1144d088e1558249075210bc2fa84c881eb14043d0876b09b5011e3588ade807f0b9c1918047007e088c4ee8189139617d428d805f01823bfc3cc87ed0dbe1f241d9852f037e05240e084110726140429c82d5097e263c32380ab01ea095a111c2e7007e0c8c0c482e700be03040ab89c681eb0fdc07a403f86460cd411186b1007e259a111c323066a088c1978936844707241918968808f0c8c111804700be030411889e312a627740bf88070f320a9c4e5423180be030428e8157138a27241ab8946808f088c19a851d06b625344a889370ba6442c113819910320e1c023871d1f1224fc0f9867f068a08c47c2435b8a3a07244b3896b06af0e34113432383a22a740e881cb13e2017c060832306a71ac454a433b8d82191a19cc9a50572268a19bc0b303410cd64a981c912d90cbe0e4832e866725a4198c1c9129d0cbe117894686531474035869486472a740ab8a72863f072c0e889f0863b175c44e4319998e1adc66443178d621ab46624313875619bc36c4311978e3f3c59743098f32034a181c1f505390c0600d80e885ff26247e789da85fb074451442278d561c1a008c011044d055e1d5815682c71adc0b141d78d72075a000c57d0001094635c825085070a0c26140b9849a02e2065c3c1019500ae260802a85f7030400b42f98d7a31e2128c5d30dd5093e127825108690bd628084ff136900a6124802885e324f44cf817f13350bbe28e8c9685db289c06f8a2a85d717d416a4279817a02ec13c42d58bae0b52174c103037d0b9e16782e183aa074c4a742df87160aac36940298712066c15c802885b701ac15a42d58556188a169c79901010b4612482ab05290b3e4d882cd83a2295a163c5f318850ac6265907a807700dc01d42a78bea034a0c4c9e10d6227620c2c9d90d6e277a0a1c189030a015c0a142a5978e1adc5e24227802a07d411342a18d12177c197425ba156096a14ec3b301e6053c14dc34f07a101be0378f9a81eb144c22e916f091203d4343805084b7096c30242918a5e068c33b86bf03d61454259402d89ee00b2147c24d0722) (q (ReplayFast.packedGroup 6 0x1fc08a807f0282024c0c940bb8ca603ac23780ce811b28640758a0480f33bec128402d8a2219b41c180b3005a3f3c40388110ec21b84826402d8bb202cc1338fce800b039c03c80bf005a00140ae8647011a2c5a04bc0bd03dd02361cc81f3068a087411080bd012e0b040464097868a0b941b28f84811b047c2a2863f043a057c05582c3011a083c10f8f62805b039c01680bf004f09340d1802701ba058405a81551f5e00242bf402d97da07a40738079000a0e6433a80970256059c05d81a30766191c29786a900be0a740df8411018203540948149020602ac0fa809504ee09cc2f082a1048e00b42dd8241041205dc0cd838502fa0eac1d38b8882fb19bc0be82b921a505f66058c130de630920bbca4314c22a345128a6f07461bca0b3c349198104ae1a481e9000a2efc6138cb9198232ac15c85f3025502fe00280bb82ba071203ccc5b034a001200ac6630c5213342d3817c80230ab41494005800a275c00886ef162d004600289d7002a1aa400890e51f420e6c1d981668023039c1cc800513ae3dcc00a8691002202f403c80bb049a0ec438a8275040a15047d682288177039c05e80bb0d520e647b98177017d03261d680c882ef039c0448fd30736059e65c8c73177e2b640648c8c80f3039c35483991ee61a442e78271000601e438a801d0182309c6398c8d074e1bcc65c4079817a02ec03c80bf817e048485e80c119721a440c740bf817e32e203cc34b013608f4122859f1fba109403c819482b7144c1ab401181ce0e6400289d71ee6005434887e100221aa4073800513ae00540ad8089162d056e65c80e707323dcc05fcc2718e62efc56c8c8d074e032200ac1770009004612683b10e2a0a3c1398035002a00441648faf02b501fe0de81670381013e1c1824900fd006e00d80bf01ca013a0eec0d722c903f6162811301f9039e0738cb882ef031466040e783ba05dc1c9863101cd05de0bb8b1683db0274268819682ef07741c980e706960f441cd86ef0d521964096809b19822dd45df817715b106060c081b0824f4484802812681cf077407381c507663e1458b418f83da2bcc58c8b07031e2c2a073c1dd01ce0e4c81e81c501ba00640aa81e900470d3c0a58023017e027c07441e983ba0e4c3398b1681cf2dd41a481dd044607a407381dd04460ecc1c9829a83d30ecc0a78bbf07260a340f4868102d6206440e8fbd0fe231cc13282eb14dd0a365498c7706863242073c34903ba088c0f683b313ae0e4c33983d70d520a3459a8b59165a2de45b28b4101ce121c5b68ed70182017a146c1dd04460ecc1c983d70d5219cc1a481ed0c0e0a345128ba917862e245d0850f016617042eb88311f650a361558249090e390c71f8367051a0dcc2e08c8c86e7206440e83130fe22f841758be4851b2f445218c0b18260e0c05985d705190d9e5f88c2b152631dc1c182b90a1e02cc2eb84ac84472b645ba8bbf18e6088c6464355862620621a4c0c503b90d0e2eb82650a1e02cc39b876b1f650bee04d8f96851b149c38d426587122032125c3890bae02cc0408fc9204107b60f6836717850426084911482ef0aac124817683db17cc33341dd83ba316a0b4c39702d107964bc81e483bb0f0c00281a5839e2a3a0c8c09d051901fe2fc807e829b03940c9408781aa026c0888190809b026c1a1816e809319748ae851705f5001663989d7009a1a440248179000a316462e814d03ba201c7c38087157e11241138b9700a600cc62880eb1801021e0268691009205e40028c5d18b205342e9850d0836021a0a6c38d14a50016026869100921b1c0bc89d704ca00140a68cbb15ae14340298033042a32a4612824b034a03aa0a6c14d042a2b6c286825103da201a10ac24d06a905362f4824b029a143412888071f0e037c7aa82af16c905365bb82af1f06323a002ccb9009a1a4402486c702f2053428685d304a2201c7c380df17521a44156819f000a3d520a6c69104862f02024cc5b00922c5a036c3a10de90126026869113ae0854024806d029a1acc348821500da1be41cc83a10cde1b2413289ed0a1e0dfc564842f01be149c2f88ed71032030438587910ec6070c057843f03623ecc23685cf0df62b42024ccb9009a1acc4eb82150d221b24024837300a6055401986630d0204a42b38f751eb6206c15783c50eaa2d047b0877506922cd21b9caad055e175c7c18ac88093071c02442159972085435983a10d221b241b98ab50c0e2ea42f88ed7018245740de8b890cc615ac7bc43738d661a44121c607033d085635983a1038e28940648a6e82ef442c40e873f0be60a4c10482430b5e05da0f6cf8701be2b22024c049142244cc537419f8be60ab47ab40cb81023f8c1b6404d98b6275c06581ed009a32e42e98cbe809b01340cf824d042a2b741aac15500660ef406e8139027a0c5c05581c2842b071c549419f998632f45e1819f192101360268cb8829b2a340e38ad682631b2c0d5404d962e0a0c1aa80b515b2026c02686cb06e60e0428681dd100e203c38987990f26071c5218a6f0a523ecc05781c3018204c477f814d150501361a18215231613ec2de804c86ab0dd4365835486eb0dcc0e38a25033e29ba1b9c1c715210d760ba8f5883db32e4065824b0bd207b43658b75055e3d521aacad9035714c41e085fc819732e40d580cb1981) (ReplayFast.packedGroup 6 0x612f8000801b07343904001801a0b340708969001a00fc16682cb023a000405a815f0d92023429c81b70f7a01ec0df8110811b0b3401f815f0f8a1f1c7c38799011a04444d789a9136608ac4d5408d83a6251c4a980df129901ee0e981d51276251c4a9895122722532006c2cb00f601bc02284f109ce13bc06e808b077a456c0d18001001a12fc04681d301ee04647c9848d05b20b741bb8253003603a2046c4bf059601bc02284f109ce13bc04583bd22b6068c25a81191f26122c24682d907ee0b741bb8253037500f60468a0e801b0b2c03d806f016a00cc1de915b008a139c0f080dd000200f400681270f7e30ec0e98a5b14d244e4531412796a6074c0978a08801b17a4331812718c6074c5448a9f03de003418e8a66825f074c03c8a12824f285c0e98b5481df04640f6407b81c20004390405993de074c5604021886a09fa000c2cb0042047414b80ef0762070418b82550032055405a804509ce13bc06e838f0ebe40f40d181270d82000402c82cd0cc627844ea812f0396276202cc1b7042e1512000c07b0296134c31f854500020bcc02c83010949072e7a68f690c2a0ca20e0c02101c21f020b4c51d00d603c62e08acc80430c8401040ed81d628fa010c0e115be03840108ab1068e0b2c872822f02d2146407840218642038401080ed15c50086070834705964394117802102d3125425f873d013a3e4a010c2cb21ca08bc28c808901c22b940108ade81c31c8c121872b0e46072c0e4894f048a038439180ed859604b435f83471db60472070c72304860d1c07681c914fa0b2c872808904d205a40e482510382206c40e86dd0e7e2a5412483a90392147c15585f3002e06d414980cf0412193432980e1148909a616590e5045d05a60e48a1481db03b41b1800e81ef07cc543409b96de13045b5408b82aa04f409c803301ba0ef4049809b01ed019e0aa80dd077a03a407b812700ce022a01ec3970d9205a43458579007a179a12dc9630982259212bc5050a0225120f0c51d03c104be1b789e081ef0c7c26f40679fa2019c151407b86d603da033c29f1f5e3eb42d1806680ef01ec03b411d845e0224037811c80f31aec03c411d859a04bc12b87c10392254c14b8941023a251a12bc25b12d104be166812f076a095a133cadf0d7a2b0a11ec23d039607244a5423d92ca07444f5422f843e01bc56a81c9150d087e10f808900de08bc11e425183922a72117c267039209441a98a9d045e29ca133c03f068e0e3c13383d90fde0f42133c03f068e0e3c13383d907a20dc45534267956200fc1a3812d008e2b941d5816d15bd0946395803e849f0eac0b6423d847a07245324245868e108a121c1cb066108f60378ac6845308a42fc85f515c108a61148ace840309241558201006108a62f98aca844b0b344db42238a0614144f942218126007a10fc06f043a074c0e689f0843b2b0c0e48a5681eb0e242eb80b301e9044616689ac80e7133c039408980de2ae40e48a28810f28041578a2680df021c037808902222e020fccefb02fd04461908b9a8113059c037c08700de04441e0853103f201f41449115211a104403b80d5027204840498bdd03561afc10e8391011202ac1e881f5031610b402ac0550515087688a80c105122fcc5f4821d17c62f4c1278b3a84270aac109421d82c62ce2091c6bf0245081635b8bf4822301bc5fb811103f201bc04c820501122be2102c21d17e62ce41d5816d02c62f8c1028af4843b0eac5f38b3302da2f7a102c3930cb1065640c881d22e21b7c0ca41f980de05da0f8c62f05910446037808717b902665fb86b117e501be0438099078208147d0806e80ef01dc88b81ea80df423488a80d5078214c42088111027207c4055806f160107c688a83c1018201d48ad8677034607c4098839706ee0adc0a4cb53029231146308a57180609241c485f50556066c1d181f883e3445429883c103e202b47bf81ea841f2a545398a1502c62a6a102c0990782021c1678f85059a25ea0fac53107820e540fa81ea83ff251c49d894d02c625420fcc29509c204320fac22521a106fe26289b08133021c0df832118ca1b2413d80750c0e026433183191ef217e4163409984f601fc04c84bf04d2147416d8c4482db0aac0b641f3898229f20f4c2b503d106fe0df812a83df194c52241e9814e29c20e0c0a7152906fe04381d1037d069621781a4837f26c41d98256834b45c40cac4970899063e28d853882fb0b340c44087810e074c51a4177859a268a0b6c51d0be6175c76e4099899a01fa043c099010d059e4ce81a71745021e0e98a2880eb0ee415f915d067a04fc03a81af010d040e28e851b14ed026608183c10a620b8403e8289222a4234208826301aa04e4088812103561aa404c80ab00de074c4fe4099805e030404c81d301231d240a4839f142a2a5443a8a8714e6291412485f504260a543a0873f0e761384271843108661e543f6870108aa3dec31182bb057a15840484161855205b204cc2a901322bb20afc51903f1052628c81fe82070f0c0818171023e0f0c28e82e103a61b2454a87bd014e097c53e881f0f4214e425f84c100fe2a1a095c2cd129d047e0e98a9c822b0b344f04103878605e40e98a9d07861b1c1218a9481cf297c52d8a3b00562972061cc2d150a29ec0158a70817f080c0618a5e80ff))) (q (q (ReplayFast.packedGroup 6 0x440e98014805705042668182802b068c5458a9f0a5e456c0a0845d037a19d428982b106b213f406a80150b8e1a3a00dc06d0142006c28280eb103a1b7c40c851900562d745b38109165d00ae037850503361e441898bab174610bc05984410bae2f1200dc0a10a0a01b4075881f0f42207436f88190056146424a82f7002200041de804502aa037404584ef09ce04a4069806701d214e425f8c7b003632540ee85ef01d9034e0cd80eb1032194c1d3866f0a322f7415c83850d9a0c2c1238209053d0286036802b092a034c54d802b14ae01bc17b84950cc60e4c32c8607014227da069c2f714ae019c54d406d8056319466483930cb22c8a033c155027204f40458393207a19640c58066805700041ce811f0ca603ac40d881d03a61d5436f811100de0ae41938307005628041bd806d050e0a1450580d3141100ae1be802b145104460e9865302aa04a43ba8a34821317e416d80ed8a320692035ca87190e2dbc0cd806a81cf074c52040a18142066c075881906262bb2050ca950ca617cc77280a113e9033e5ce80f3177502ee51181d31729026e1cf83a11455019652c80eb1471014e1938a448027004c3824011802202d4144807d00de014c032819b03a631ac04d8c1716d231245d683a3021209240168c9a813701bc635819b0512146405d8109194a033c04d8bb31836038612483a30059033e64081df16d502ee88a80c116962e4c61e824b189501960298011016a01f41448a5d141a288451f8a6b00ca293c0848a7f01ee077a032c3a30492445406082a9023629ea029c011222a030405a806f00fa1d1402981d300ca31b405d810919663fcc5b1809b041502ee5a68b95187e146c1258c5280cb02d4037810b211a445409480c10a32130422d80a300ca00a4622810919290196037810b0982116c0518c3b021231ea029c011016a01f41448745002e014c5118a4114be283c536806514a2042454480f70f7d01961d18249222a0304154811b1509014e00b908d025244540608a6514e600a6260842f0a721f143cc87a908a60b8c0674011802200a40e980650176014c0798c9880a730d462481bd00a603045c98157187902ee62780f31939019601481d300221d140008ca718d6019405d80e1190202ec28c842f17660ad42fc819481c312fc24a8110817702ec0708b61174a03d463f40e18a320b6c29c87c50f8e3e1c3cc822b176102ee28c80330a721f143e38f870f3203ac607822b183101960cd800117ae2d2c0598c3d00ca12fc04e80bb1726055c02780c122ba2ff205dc38502aa00cc0948bfd057203ac2ed8819064a1c2c0c040658a320b6c29c8b930f8a00cc7c38746805300443a28a5d150201940148a7880cb06f402980c11442055c5354029805229aa015c2a9064e01b2014c1f30a3a0b6c29c8a210f8a00cc7c380ec80231d14000801103a600a407981e1005602ec0708065097e039c08c80f301362ee41278cae823303cc088c08b02aa0374019813d027203a413681970696019a073c0f318d90196079806501ce14e43e3870b0e0a2d8c16d8b2a81cf2e7c16d8c6681c303cc0f08b7118de1c1438587c70e6614e205dc00101e62faa015c0f303c2130401580650176030e337810b08b613040cd85390f8a1f1c3b3870b0f4a142c23c843717460b6c63440bb8056130407981e103721c2c63e870516f9019604580dd01d202bc29c8fbf0a1500ae22d84c101e60784000806f02aa00cc09485390f8e00ac05d9171179e10bc5e6402b80022fda014c02b18ca19bc28e8065005200f68ae814f018230dc5ca8157187d00a6000803d0336030c0148b49169a03845934029846a19bc38287091f0e04d412c8bfb00522e42061cc3317f22d1c5c7806b86aa0ad2032c001007a066c0298c37169a30fc0598705085e1c24386870b0ece1e4c3e3900b08d214e201ec06f00a62f62015cc65007a0004015866f09821464032853905b61f1c6198b490e161c12032cb8f164e01945c8403d800200ac337851902aa00cc09480bb17f22fec0328b3c805701bc0198bd500562f2a008c745002203cc01e806b22ba030408c810301cd01ae3a28011007a03cc0358a411516297c5078a23074e05b4061406b820613040358a9c807b040c0aa8033025200f40798a86807b130429c87c50f52033c0f78a9c80231d1401e801122ba053c060811102332a2c52f8a2302ae29b2088c65d0a2e039e0738a9c809309242fc815700920aa452540e789820c32008c745007a0042070c18d02ad00f600080e100a600cc01e8a8b14a2297c5078a6d225a030a01ec4c102061d1429c87c50f8e1f3c7c387990dc600f408880c301d60c8c07341119492296454c8327073a05ca070c06f146e014c0198a31145e00ac516406b80d60c22063c6c10ddd024612482a905e20122046c4c10265021e51481610121005e28c81fa802301bc0088a6b14f628345278a81147e288415a82af06fa1f0c19387728023040c0088a07149a296452a8a1d05b609242f882ab0982005c0c68a508023040c03787c3011a01ec40e88210e7e1fc4371801102c2021a008c37b07960c9c50d8c2d140a28f42f98213033209240088625018e0842046c06f06f61f0c0818a7714322a645248a2b055e0c9c1e5876d0ee21cec3d082130a72030426081bd151501ee0f482ed143d) (ReplayFast.packedGroup 6 0x1dd200ac011042a040c009801b14ca0d440388807102612fc7c386e300f600544ff813f05f5006e00882150c0e004c01686c90036007c012802b150d009600881030a0214e410a809b01ee29cc0de80c1004a01ca00dc6c90a0200440818215003614e40f98a9b153a28a41cc8513016d006e0088103042a004c3e2801b1f0e1e648ae807b018229dc0408a2a80e728ac3798a1e803f040c3e2801f1f0e053c10180ba80e3143403c406d8d66067a035c03f0449019e35b868c80cb05c4223406185ea275a025c03104ad00ce019807480930b2c08e4045859608ba01cc0fb03e100c60ae82cc805f19d4150402d94ca074c61d401f8f9e1b8c3e28f87002a01ec0b58a1c802b005452c401b8f9e1b8c3e28f8700ca0c2400ac37b1456292415680488027085403740118026004400a81c91561005650a80138036072454a802d006220443d0880f0f26201c2ea8015002619f4281866d0036147c0ce85390f3202742688a6514e6007c217916308be1d9c05783ed01d2030406d80d704de039424b81ed091e064c543834b026e050a016c02f153600540168012805f2a7454a801b013a29942eb8a73075a1bcc15380c108f900b61da83930a261afc3af823703ce01847e3803921563fa4350401b80222b7c016801100362ae40b18acc8037005400d802f0dde1afc022402d80222b7c017801500360d2c00980110dde1afc111802d0706012c01888110dc213447be80ff022e044c0d081c3015e06c44f8404b8dde1afc571401b80360054063802f80222a9a00dc01b002a0e4c016838300222b7c57289f1157214740cd810f05722af43398aa6803700541c980110e2a2a9a009c01b0392004c50a401b80222ac4009c01b00260054000802f0392147c54d8a950062201c3898071013a06440398129027605140928a4500960e948a480e8805f006c0e48015005e004c00d8a9500ce021c54e4067802a0e4c28f819d00e20e0c81e81911452051408782b91489006e0088ad300ce006c017801115c63fcc5634067802a0e4c00d819b002600bc0088adf00d604b4572851d00cd01ae1a58aa680cf0e0c81e81911572051408782b91579004e0338013039203da033c01300221cf2009c013002200bc033806b039229f2035c51f0265019e56f89f115a6042c05184d9020100be0088001005d004e008801300da2b8a017c06b1575004e00a80c50026022c009851f0e8a072454e85390f8a3e1c0174013802a004400986bf1db62b1c4f88adf01ea2ae2009c01100022aec0338ae50a3a004a045c1c91529021e0968071869627f2009c50113e2004c569406d83922a6a035c1c91469019e0088ac680930e743f3404580222b8a01ec3ad030d00be7b78a72805b00440008aba802b0054008821c803700444f84015801a004600880150512006c01e8a4503a6300a00dc015016a0044015911501aa4234090802f00de0304144802d007a0ae400d8148805b00440158015016a445406a908d024200bc0608289005a00f6846911501aa048404983c10a621044072802b00ee02d414484d103da09741a581f4805b006c5cd401f841e28a200dc1d3010d0056008802b002a006c00f802d009201bc01e8c0918462cfc5208bb903360eac02240498066307a016c01f00360054008802b01ce00cc0e98048803f006c00a80110a3200b4033806b00e2022c048915d035e04fc03680d501fa039400f8093032612fc3df8b5281232d147e785d90166201c4078f870f260be48b18b848117004400d806b181a01340368afc80e330c40368c6480d7074c033c015005a006c0088a9d00e2019c52b806d061100b600d8015006600b46068b451f9e1764059880f0f26458c60a402d8066291400dc015002200ac00d802d00de0124045806b1771022e0cd8b7118de03845dd4049941e02fc511402d80360054008802b01ba022c07480af16de31b40d48c8680370054281867d0cda146400d806f05720e1c01683a701d6206440e8f890dbe01240cd86cd01220c447e7810916cd02465d1824916b900b600a801b00de2f2454e8c7d16fa0e8c124819b00590116124802c8037146400a85030022011406e808b09de139c00d80eb1032207c3858f890f4202441c68f950c6603a405781b10a7203fc083409181d6019e40c8f89009329947e78a148037022c06e801501d202bc63e8b7d0bb23f3c407879305210056008802b002a006c048804900ce00f6036803d18ad019e6048c23167e2e1c1d5816d183901260198c2100ce2ffa00dc015002200ac28c801b0122012428280a1019e45740d7813f00da035407e80e5003e024c0c984bf0a721f147c38c45056a2e6a067cc0d168a033c5c540a18066300c0338c2e8093024400d8015002200ac05080d322ba01b452680c1140e012450e40d39436281451d80cf875605b461640a18066291c0338a388123006c00a81d300e301c450a8a2901222912038c0331489006e00a8011003630c4036d15d035e04fc1a080d501fa08840b7401b823e319200ac0110056006c00a83a700da074c0388c6d002200ac5b78bb902da32ba038c2f718aa019c659406d874e02845078a5f144605b4542401580360bdc008802b002a01b465b8b7118de315c03380711962033c16a84ed04c900ae0de80d901aa039401540a180322a1a036c01b05ee)) (q (ReplayFast.packedGroup 6 0xcd400680f30021003600481db001232ca001c065002e1af40048caf000601f400640178006002462a807d043900360e6805880131aa4004800d045a0192006c0170012003405a80090d523b6c0084017801200343548edb0669003600480b5001a1af410e400d801202d40458266801300241a9800d03a2062200ac20517e500260068009092a004c091823080270cdc0c2400d8026003435886a900121bbc591401380121aa40d580c5066a00460e48232801b003400486a9002208dc1c981e2802300341a9801100de004a008c00d06a60044009c1c9008d00460068bc5185a00241a9819b0d52191c64981fd009e331a006c6a9152a07240d58ade8013002400886bd001a295a008c00918c22a540e782a4801b074415240098a321aa429b800d0d7a1ad40e981cd00b22a6403780a51f22445484682890c9a17bc060812914e230b40048774801b087435481ab00c900263ab87590dbe1ebc251400385a2069c15240018006090c00a80030062004c030803f0002257c4b2825b126e14644b380110a7225ac3e287c7018a3e1c3cc896d04562582000c0150026000c01f81a30766003403780dd02aa0074001803f0062002400089a2801b000c01f800d003a00340aa80dd016a0b2c0018031007e0ecc1c98027001e005c011400d800600fc018815f076600340629115211a030406a80d90252007c010801b132e252c4e9806b1382092c4c240218766068c1c882b302a60f4200fc5150a6219dc0d18435004202c407c81e508c9006e018803f02be0184012801f003613044e68995137e058c4c14025806226d404689bc803f272401489d0803704cc3df89828027000c00980150f82000c01f801b003b02d436090df0039006e0aa80dd016a068c1d88003007e00240078001003500760aa80dd016a0ec4360800f1e1e1d7c00580228037008c00180310726005e339897a8027000c3e080030062004c00a8003006226ec0018031007e0034062894f070a066c00d801d211a445406c80c10cee0ecc0d18049002e0e441e8815306ee091c00f89df0cda0db44d283390952201a00fd11501b203540608531211a0ecc0d181e5028e007c0034017807e00c40af81ff002e02cc12582011391007e0628003009600fc018815f00920e4405583d10ce6054c18a894f0566016c3028541041a190c06680510af6123c25f853900221f1416989c8803b000c01889d88037000c0b340178062262a004c24d00120d6a00ac00305cd00360018015009600fc018811502ce275401f803102be26ec00689c6802b000c095400d8bf20b6c00682b480270124037895a802314140fc400d9032207436f80ec800700540088013042a09340068505002e0e443f5911321ca05641928acd15be2af40168ac7085e000c5718207005e174c3a7880f00362b4a001c0110026085400b8acd158e10bc00690e5005a0e143f58abd05722b7c7c09113064a14140cd80c500062b94569866f01e2009408588190e9a1d8c23582d68037134418780a8802f004400f8013802600560e4800c802700342828011003600540098089005a3e045668fa1068e087c1da80ef15ca1cf416d40158022006c00a83b500723f4c5534015801a0e14008801b0fd60274282819b00a6005c00a8acd157a2b1c572822915be0ae41d182db085e19bc15a8157097e206440e80c10f221b3436f87f101d20a042268625015e0ff42d78083087d005600883910cb200540608b23161a055c584401780a6004400d87eb07220274006850517922ae45c580f30766005415c8bb907a2035406c80c3064a2ecc00b85da80370034008801b007a0034282801d1586311488a908d00fa0a2428d80c101aa0364094812100ee31540718035187600a4626403d801a141401e801d18ca2b0c17e8c451032207440f85f90dbe1e840c78c3b02ae03b406081bd18a9014e28d82ee807b00340e98b9a80730e441da83d11fa603143f5809d222a423403e80d503ea048403b818b085a02f402a403581ca027426883f703da097402b82390699005e0948016805f05fc563401b8596004c00d402d80262aea012c00d0022072410a850502d1007e10a801b001900760e9800c803707243cf401789a20532006ca95003a005c00d8011001a299454d8a2906da201c7c380a7153a0ed47e989fc803b006c00687f51469005e00e80170a3e0674008800d0722006c38a911321ca093438f8a73153619b41038a650ba60db4403880f10221e4c3d09163031e02bc25f823f015229f200bc0170021007600f800c80372a54006801d003603145328a2914e6032454e401d801a006c00f801122260c9406287eb004a2992001c24d07620e4438a8f0f21ca03143f5851302b6173c3438003006a007401c80d701b600bc07286710a6500965398a45153a170421783a50572206c01e8755018206d4182805c803f439451a401b8022003400d8a6513e2004400680c5145229cc00f80c1002b42f400a813d027202aa00fc1571539006e06287eb00c627c200bc21513e100360068a56802b0274074400d801a295c54a8011002a01f488a80c105120854009802d002e014c1bd8a29055a406c3b687990665005600882150026040c00a8a711532289c531842f00f617e40ab85011036207406082db0eaa1b7c8ae81bd089a30b4542849b0932) (ReplayFast.packedGroup 6 0x60574000400380ca00a400680050012006c0128023000e000a000c00b00010036005802c800b009401182830d52001400e86ef0001002e00280248013002c7d283b500461b04004400b86960072004c6ef0039001e01d8017011900160058097000e003c0088009002a001400680648013004404b8007001e002c0098065001a0114036803900d60e1c0044013804605e4363802b013a181c04d85ed1eed0046009801100ca133c03f4011800e003c0058097002202a2004c2270a4e0022008c00b014a025c00580110702004c11d80070046003c0bc839f039e053c02880a701110056022806d007201dc1af80548027001c011800f02f21b1c005809d0c0e3d5c009806e801f001c011800f005e0192008c15d0125003e0ae8007002100360e786b9070208ec0238051009e0ab41cf85d3065a3d7a005c00b003602d40068097042a009c025805301be20647c4835100a100360038023016a05e404b803900aa003404180090b8220647c4817f00d90036003800b00b6037405c80568017001c01180b502f2025c005800900aa005c036400b816a002c02980070022002c1578097000e008c05a81790d8e037413e81b302ba01c438b86fd2272034478b400b8032001c01180b502f2037404b81cf0dca201c7c3800b01be00fc03d915d05fd002e05a8007004605e404b800d002e00da003c0230006001c0058607013a007c03380150766008c360800f1eae0cfc15580588017007c003800a803f001c010801f0061008600a8007003200cc010805300f202241b08050804300cc0038015004200ea019c00700cd008637288071f0e005c04385c1006d005e28880b300650056003801b00460cea003c3b30a6202d4846911501aa005400b82630636017414480070ce60cfc35380950722054404b801b0baa0aac7808f4b02f6019200bc029076600747c2908d002e07ac0fb864d002a445409480b50cee068c01a8021007617d402f402183460ecc33b9115211a04a400a801d002e07ac3268f8503ee00d41c6866d033614c435786a901820e443398377048e02340bf88070042012434d803c804317d4336819b0ba605fc21788070082010c3cc85af08a2027c120826b1e0a00847a2403583363e140608023009a024403485f5070a00d41c88fd30ce60ddc032807d048e0e8c15c81650ea61d5c36686df09ba020201ac023012217a40508062802f005488a80c1016a008c2f780170052017c0268063012200d4125814f0a4201ca02fc06100be0232030c085003d017e16f801a802f008c00186470d52007401180b504c21ed404783b31f0a005488a80c10076005c03a80a30119010602081ac80bb3f7c41586a6802b02d400a4035816a005404b91150182017c01d85f505561352018c67d0d82191c0188053009628540238527020900c6323838d006a018401880990a4e089c02e40358c0e027401d86e5100e3e1c01a82ab1ead00d604585c10069007e3548067003e0cba019c5d30d3a05fa009c02305061b2c019802f0cc6027430380131ef102960e78046812f008c001408fa22a03541e082e904f2025a042c6a900460214141405f8d52029400f80b5011d007e336853107821aa435285ef0cee008c0d1863d050600a400f80b50c8e017c0cd838d002a006c06080ad055609241d1810d056e0ae41bb838f002d002e0aa80dd0766008c360800f00160f5a037c023012601bc054c05500720024022838d0a4e089c0364093855a011c0e78092814f174c1958f5e8147148406540978722025c18182768143175c1b4401180ca00440e78028805b00440168028800300040e2409d80020a6204dc00102e902660008b2c812700044cc4091800231d2046c00118e5022e0008b888113000452140878002302a041c001180101f60008c2880f70004641407980022a0a03bc00118a101d60008caa80e70004656407180020762037c00118b901b60008c3880d700045ed406980022fba032c00113ad018e0008b7680c300045b2405d80022d6202dc001169d01660008af280af000457f40558002294a029c001152501460008a60809f0004519404d8002323a025c00114dd01260008c12808f0004512404580022e5a01fc001138500f60008be48077000464640398002317a01bc00118ed00d60008bc2806300045bc40278002073c4eb4021806e1ffc3748fc500d2148401d85dd0a0e116c21787b11dfd00160008027000a2a3c0188001000a32fc3628cc102f20e8465c82af038e075c0108ad90c76013400e40278002009c0118a8f198200c610d802f816a04c2013c023004a00a400086910d8600b45ba8215004e2efa016c001043500a60008a8e804f181c0364025800232e2011c00100090086000835c803f0004613401d80022c5a00dc00116e9005e0008bec802b00045df4013800215ba008c00118b500360008c90801300046204003997e000600086a90012000c008800d013200543778176801b000c354800d0dde05f400180c50006003435486ef00250056006800300121aa400a801102ed005600183b5001a1aa41ea80c50029004686f8044801b00348868002801b0b2c008834f02fa003400180090d5218f4091823c801b1aa40f1863d001900460088003002e03cc062804703920d4a00bc0030012031410c40118006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28313 : (runProg 6 (evenMask 217) (s28313,get4 s28313 0) p28313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h78 h80 h88 h100 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R Z5088 u78 78),Z931,Z931⟩,⟨Z1783,(R Z5658 u112 112),Z1783,Z1783⟩,⟨(R (R Z2834 u103 103) u120 120),Z6406,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z4192 u20 20),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1151,(R Z5177 u78 78),Z1151,Z1151⟩,⟨Z2177,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨Z3181,Z6560,Z3181,Z3181⟩⟩,⟨⟨Z460,(R Z4620 u102 102),Z460,Z460⟩,⟨Z1374,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1374,Z1374⟩,⟨(R u45 Z2331 45),Z5988,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3408,(R Z6824 u88 88),Z3408,Z3408⟩⟩,⟨⟨Z585,(R Z4958 u103 103),Z585,Z585⟩,⟨(R u29 Z1504 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R Z5108 u78 78),Z979,Z979⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5696,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2861 u40 40),Z6444,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4278 u20 20) u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1196 u88 88),(R Z5193 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2204,Z2204⟩,⟨Z3259,Z6596,Z3259,Z3259⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2393 45),Z6024,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,Z7224,Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4978,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z5554 u102 102) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2612 113),Z6210,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z5132 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5727 u103 103) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2993 u124 124),(R Z6478 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z300,(R Z4350 u112 112),Z300,Z300⟩,⟨(R u93 Z1286 93),(R Z5264 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2243,Z2243⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z6660,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z545,(R Z4909 u78 78),Z545,Z545⟩,⟨Z1445,(R Z5449 u112 112),Z1445,Z1445⟩,⟨(R u113 Z2506 113),Z6066,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,Z7563,Z3542,Z3542⟩⟩,⟨⟨(R Z774 u80 80),(R Z5030 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),(R Z5579 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2681,Z6250,Z2681,Z2681⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4138 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R (R Z5160 u78 78) u102 102) u112 112),Z1111,Z1111⟩,⟨(R u109 Z2121 109),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3047 u124 124),Z6518,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4418,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1348,(R Z5309 u120 120),Z1348,Z1348⟩,⟨(R u45 Z2309 45),Z5942,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,Z6690,Z3337,Z3337⟩⟩,⟨⟨Z568,(R Z4929 u103 103),Z568,Z568⟩,⟨(R u93 Z1488 93),(R Z5481 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),Z6106,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7732,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5055 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5620 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,Z6288,Z2778,Z2778⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R (R Z5093 u78 78) u102 102),Z936,Z936⟩,⟨(R u100 Z1799 100),(R Z5674 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6414,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4224 u103 103),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1156,(R Z5181 u78 78),Z1156,Z1156⟩,⟨Z2183,(R Z5827 u103 103),Z2183,Z2183⟩,⟨Z3198,Z6568,Z3198,Z3198⟩⟩,⟨⟨Z475,(R Z4648 u103 103),Z475,Z475⟩,⟨Z1383,(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2335 45),Z5996,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,Z6880,Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4962 u120 120),Z599,Z599⟩,⟨(R u29 Z1508 29),(R Z5527 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),Z6178,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R (R (R Z5112 u60 60) u78 78) u124 124),Z988,Z988⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5700 u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2921 113),(R Z6452 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4298 u20 20) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨Z2212,(R (R Z5853 u112 112) u120 120),Z2212,Z2212⟩,⟨Z3264,Z6632,Z3264,Z3264⟩⟩,⟨⟨Z512,(R Z4720 u120 120),Z512,Z512⟩,⟨Z1416,Z5424,Z1416,Z1416⟩,⟨(R u45 Z2397 45),Z6034,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3501,Z7280,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z682 16),(R Z5003 u102 102),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1567 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z6218,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4110 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z5137 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1995,Z5732,Z1995,Z1995⟩,⟨Z2997,(R Z6484 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z320,(R (R Z4358 u60 60) u124 124),Z320,Z320⟩,⟨Z1304,(R (R Z5287 u103 103) u112 112),Z1304,Z1304⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z5872 u60 60) u124 124),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z6668,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z551,(R Z4914 u78 78),Z551,Z551⟩,⟨Z1453,(R Z5456 u103 103),Z1453,Z1453⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z7629,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z781 16),(R Z5034 u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),(R (R Z5585 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2714 113),Z6258,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4160 u78 78) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,(R (R Z5164 u78 78) u102 102),Z1127,Z1127⟩,⟨Z2138,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2138,Z2138⟩,⟨Z3051,Z6532,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4503 u60 60) u124 124),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1353,(R Z5321 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z5958,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z6696,Z3352,Z3352⟩⟩,⟨⟨Z573,(R (R Z4934 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1492 93),Z5488,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z6122 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,Z7821,Z3596,Z3596⟩⟩,⟨⟨Z883,(R Z5062 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6358,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R (R Z5097 u78 78) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1847 100),(R Z5681 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2844,Z6426,Z2844,Z2844⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4242 u60 60) u124 124),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,(R (R Z5185 u78 78) u112 112),Z1167,Z1167⟩,⟨Z2187,(R (R Z5831 u103 103) u112 112),Z2187,Z2187⟩,⟨Z3211,Z6580,Z3211,Z3211⟩⟩,⟨⟨Z488,(R (R Z4683 u60 60) u124 124),Z488,Z488⟩,⟨Z1394,(R (R Z5399 u20 20) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2339 45),Z6008,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3458,Z7050,Z3458,Z3458⟩⟩,⟨⟨(R Z612 u80 80),Z4967,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5534 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),Z6190,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4065,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5121 u78 78),Z1023,Z1023⟩,⟨(R u45 Z1885 45),(R (R Z5706 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2942,(R Z6460 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z256,(R Z4312 u20 20),Z256,Z256⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5219 u60 60) u124 124),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2225,(R Z5859 u120 120),Z2225,Z2225⟩,⟨Z3272,Z6640,Z3272,Z3272⟩⟩,⟨⟨Z531,(R (R Z4726 u60 60) u124 124),Z531,Z531⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5434 u102 102),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2424 109),Z6046,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3527,Z7323,Z3527,Z3527⟩⟩,⟨⟨Z696,(R (R Z5009 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z5568 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6226,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5142 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2000 u40 40),(R Z5738 u112 112),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z3015,Z6494,Z3015,Z3015⟩⟩,⟨⟨(R Z324 u8 8),Z4378,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1322,(R Z5293 u112 112),Z1322,Z1322⟩,⟨(R u100 Z2283 100),Z5890,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3319,Z6676,Z3319,Z3319⟩⟩,⟨⟨Z559,(R Z4919 u78 78),Z559,Z559⟩,⟨(R u29 Z1475 29),(R Z5460 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2514 113),Z6086,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,(R Z7679 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u16 Z790 16),Z5040,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5593 u112 112),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2742,Z6272,Z2742,Z2742⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4172 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R (R Z5168 u78 78) u103 103) u120 120),Z1140,Z1140⟩,⟨Z2150,(R (R (R Z5807 u102 102) u112 112) u120 120),Z2150,Z2150⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6544,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4538 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1357,(R Z5333 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z5966,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,Z6704,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z577 16),(R Z4938 u20 20),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),Z5498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z6134,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,Z7844,Z3618,Z3618⟩⟩,⟨⟨Z908,(R (R (R Z5070 u60 60) u78 78) u124 124),Z908,Z908⟩,⟨(R Z1734 u36 36),(R Z5646 u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2795,Z6374,Z2795,Z2795⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5101 u78 78),Z969,Z969⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5689 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2851,Z6434,Z2851,Z2851⟩⟩,⟨⟨Z181,(R Z4256 u20 20),Z181,Z181⟩,⟨Z1190,(R (R Z5189 u78 78) u120 120),Z1190,Z1190⟩,⟨Z2197,(R (R Z5840 u60 60) u124 124),Z2197,Z2197⟩,⟨Z3235,Z6588,Z3235,Z3235⟩⟩,⟨⟨Z501,(R (R (R Z4699 u60 60) u112 112) u124 124),Z501,Z501⟩,⟨Z1402,(R (R Z5411 u20 20) u112 112),Z1402,Z1402⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3471,Z7124,Z3471,Z3471⟩⟩,⟨⟨Z618,(R Z4974 u112 112),Z618,Z618⟩,⟨(R u93 Z1535 93),(R Z5538 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),Z6198,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z5127 u78 78),Z1030,Z1030⟩,⟨Z1942,(R (R Z5720 u102 102) u112 112),Z1942,Z1942⟩,⟨(R Z2970 u60 60),(R Z6472 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z270 u8 8),Z4328,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z2237,Z2237⟩,⟨Z3279,Z6648,Z3279,Z3279⟩⟩,⟨⟨Z539,(R (R Z4905 u20 20) u78 78),Z539,Z539⟩,⟨Z1440,(R (R Z5440 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2456 u40 40),Z6058,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3534,(R Z7511 u88 88),Z3534,Z3534⟩⟩,⟨⟨Z767,(R (R Z5025 u102 102) u120 120),Z767,Z767⟩,⟨(R u93 Z1591 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6242,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4128 u20 20) u78 78),Z88,Z88⟩,⟨Z1095,(R Z5147 u78 78),Z1095,Z1095⟩,⟨Z2083,(R (R Z5743 u112 112) u120 120),Z2083,Z2083⟩,⟨Z3037,Z6508,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z331 72),(R Z4406 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1337,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1337,Z1337⟩,⟨(R u45 Z2302 45),Z5915,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z6682,Z3328,Z3328⟩⟩,⟨⟨Z563,Z4923,Z563,Z563⟩,⟨(R u93 Z1484 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),Z6094,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7686 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5602,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2754,Z6280,Z2754,Z2754⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z5172 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),Z2158,Z2158⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6552,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z4549,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1362,Z1362⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,Z6712,Z3375,Z3375⟩⟩,⟨⟨Z581,(R (R Z4948 u20 20) u120 120),Z581,Z581⟩,⟨Z1500,(R Z5502 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z7851,Z3633,Z3633⟩⟩,⟨⟨Z924,(R (R Z5077 u20 20) u78 78),Z924,Z924⟩,⟨(R u100 Z1754 100),(R Z5654 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2807,Z6390,Z2807,Z2807⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R Z5089 u78 78),Z932,Z932⟩,⟨(R Z1786 u36 36),(R (R Z5660 u60 60) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2835 u120 120),Z6408,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z4196,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1153,(R (R Z5178 u78 78) u112 112),Z1153,Z1153⟩,⟨Z2178,(R (R Z5823 u103 103) u112 112),Z2178,Z2178⟩,⟨Z3182,Z6562,Z3182,Z3182⟩⟩,⟨⟨Z462,(R (R Z4634 u103 103) u120 120),Z462,Z462⟩,⟨Z1380,(R Z5371 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z5990,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,(R Z6828 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z593,Z4959,Z593,Z593⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z6158,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3958 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5109 u78 78),Z983,Z983⟩,⟨(R u100 Z1858 100),Z5697,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2864 u40 40),Z6446,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z194,(R (R Z4294 u20 20) u112 112),Z194,Z194⟩,⟨(R Z1197 u88 88),(R Z5194 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2207,(R Z5849 u120 120),Z2207,Z2207⟩,⟨Z3260,Z6598,Z3260,Z3260⟩⟩,⟨⟨Z509,(R (R (R Z4712 u60 60) u120 120) u124 124),Z509,Z509⟩,⟨Z1412,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6026,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,(R Z7233 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4988 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R (R Z5133 u78 78) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1989,(R (R Z5728 u103 103) u120 120),Z1989,Z1989⟩,⟨(R Z2994 u124 124),(R Z6479 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z315,(R Z4352 u112 112),Z315,Z315⟩,⟨(R u93 Z1287 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2246,(R Z5868 u112 112),Z2246,Z2246⟩,⟨(R (R Z3312 u120 120) u124 124),Z6662,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z547,(R Z4910 u78 78),Z547,Z547⟩,⟨Z1447,(R Z5450 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3543,(R Z7577 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z776,(R (R Z5031 u103 103) u112 112),Z776,Z776⟩,⟨Z1606,(R Z5580 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2682 49),Z6252,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4146 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R (R Z5161 u78 78) u102 102) u120 120),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3048 u124 124),Z6520,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4420,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1349,(R (R Z5310 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2310 45),Z5947,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z6692,Z3339,Z3339⟩⟩,⟨⟨Z569,Z4930,Z569,Z569⟩,⟨(R u93 Z1489 93),(R Z5482 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7761,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5056,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6290,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),(R (R Z5094 u78 78) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5675 u102 102) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2839 u103 103),Z6416,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R Z4234 u112 112),(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1158,(R Z5182 u78 78),Z1158,Z1158⟩,⟨Z2184,(R (R (R Z5828 u103 103) u112 112) u120 120),Z2184,Z2184⟩,⟨Z3207,Z6574,Z3207,Z3207⟩⟩,⟨⟨Z478,Z4652,Z478,Z478⟩,⟨Z1386,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1386,Z1386⟩,⟨(R u45 Z2336 45),Z6002,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z6912,Z3452,Z3452⟩⟩,⟨⟨Z601,(R (R Z4963 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1509 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4057 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R Z5114 u78 78),Z1017,Z1017⟩,⟨(R u100 Z1864 100),(R Z5701 u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2933 113),(R Z6454 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4300 u20 20) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,(R Z5213 u102 102),Z1205,Z1205⟩,⟨Z2215,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2215,Z2215⟩,⟨Z3266,Z6634,Z3266,Z3266⟩⟩,⟨⟨Z522,(R (R Z4722 u60 60) u124 124),Z522,Z522⟩,⟨Z1419,Z5425,Z1419,Z1419⟩,⟨(R u45 Z2398 45),Z6036,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3503,Z7284,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z684 16),(R Z5004 u103 103),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2617 113),Z6220,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4111 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R (R Z5139 u78 78) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1996,(R Z5734 u120 120),Z1996,Z1996⟩,⟨(R Z2998 u124 124),(R Z6486 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4360 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,(R (R Z5288 u103 103) u120 120),Z1307,Z1307⟩,⟨(R u100 Z2270 100),Z5875,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6670,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z555,(R Z4915 u78 78),Z555,Z555⟩,⟨Z1456,Z5457,Z1456,Z1456⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,(R Z7638 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u16 Z784 16),(R Z5035 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1628,Z5587,Z1628,Z1628⟩,⟨(R u113 Z2719 113),Z6260,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,(R (R Z5165 u78 78) u103 103),Z1128,Z1128⟩,⟨Z2139,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2139,Z2139⟩,⟨Z3105,Z6534,Z3105,Z3105⟩⟩,⟨⟨Z406,(R (R Z4504 u60 60) u124 124),Z406,Z406⟩,⟨Z1354,(R (R Z5323 u20 20) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z5960,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z6698,Z3353,Z3353⟩⟩,⟨⟨Z574,Z4935,Z574,Z574⟩,⟨(R u93 Z1493 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z6126,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,Z7825,Z3613,Z3613⟩⟩,⟨⟨(R Z904 u20 20),(R Z5067 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5640 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2785 u102 102),Z6362,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R Z5098 u78 78) u120 120),Z962,Z962⟩,⟨(R u100 Z1848 100),(R (R Z5682 u103 103) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2845,Z6428,Z2845,Z2845⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4243 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1170,(R (R Z5186 u78 78) u112 112),Z1170,Z1170⟩,⟨Z2188,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2188,Z2188⟩,⟨Z3216,Z6582,Z3216,Z3216⟩⟩,⟨⟨Z489,(R (R Z4684 u60 60) u124 124),Z489,Z489⟩,⟨Z1395,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2361 109),Z6010,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,Z7103,Z3460,Z3460⟩⟩,⟨⟨(R Z613 u80 80),(R Z4971 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1530 93),Z5535,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),Z6192,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R (R Z5122 u78 78) u112 112),Z1024,Z1024⟩,⟨(R u45 Z1886 45),(R (R Z5717 u102 102) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2946,(R Z6466 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨(R (R Z1224 u8 8) u20 20),Z5229,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2231,(R (R Z5860 u60 60) u124 124),Z2231,Z2231⟩,⟨Z3273,Z6642,Z3273,Z3273⟩⟩,⟨⟨Z533,(R (R Z4727 u60 60) u124 124),Z533,Z533⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5435 u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6050,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3528,(R Z7342 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z724,Z5011,Z724,Z724⟩,⟨(R u93 Z1582 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6228,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z5143 u78 78) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2001 u40 40),(R Z5739 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,Z6496,Z3018,Z3018⟩⟩,⟨⟨(R Z325 u8 8),(R Z4388 u102 102),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1323,(R (R Z5295 u60 60) u124 124),Z1323,Z1323⟩,⟨(R (R Z2291 u112 112) u124 124),Z5899,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3320,Z6678,Z3320,Z3320⟩⟩,⟨⟨Z560,(R Z4920 u78 78),Z560,Z560⟩,⟨(R u29 Z1477 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z6088,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,(R Z7680 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z793 16),(R Z5043 u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),Z5596,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2748,Z6274,Z2748,Z2748⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4176 u78 78) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z2151,Z2151⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6546,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z429,(R (R Z4542 u60 60) u124 124),Z429,Z429⟩,⟨Z1358,(R (R Z5335 u20 20) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z5968,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3363,Z6706,Z3363,Z3363⟩⟩,⟨⟨(R u16 Z578 16),(R Z4941 u20 20),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),(R (R Z5499 u112 112) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),Z6136,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,Z7846,Z3619,Z3619⟩⟩,⟨⟨Z920,(R Z5071 u78 78),Z920,Z920⟩,⟨(R Z1735 u36 36),(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2796,Z6378,Z2796,Z2796⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5103 u78 78),Z970,Z970⟩,⟨(R u100 Z1852 100),(R (R Z5690 u60 60) u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2853,Z6436,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z184 72),(R Z4258 u20 20),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1192,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1192,Z1192⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨Z3237,Z6590,Z3237,Z3237⟩⟩,⟨⟨Z505,(R (R (R Z4700 u60 60) u112 112) u124 124),Z505,Z505⟩,⟨Z1406,(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2384 45),Z6018,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,Z7165,Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4975 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R (R Z5539 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z6200,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R (R Z5129 u78 78) u102 102),Z1031,Z1031⟩,⟨Z1943,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1943,Z1943⟩,⟨Z2978,(R Z6474 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z276 72),(R Z4334 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1266 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2238,(R (R Z5864 u112 112) u120 120),Z2238,Z2238⟩,⟨Z3280,Z6654,Z3280,Z3280⟩⟩,⟨⟨Z542,(R Z4906 u78 78),Z542,Z542⟩,⟨Z1441,Z5441,Z1441,Z1441⟩,⟨(R u49 Z2490 49),Z6060,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u100 Z2664 100),Z6244,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4130 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R (R (R Z5157 u78 78) u102 102) u103 103),Z1096,Z1096⟩,⟨(R u45 Z2084 45),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,Z6510,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z332 72),(R Z4408 u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1342,(R Z5305 u112 112),Z1342,Z1342⟩,⟨(R u45 Z2303 45),Z5926,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,Z6683,Z3331,Z3331⟩⟩,⟨⟨Z564,Z4924,Z564,Z564⟩,⟨(R u93 Z1485 93),(R (R Z5477 u102 102) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z6096,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3581,(R Z7687 u88 88),Z3581,Z3581⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5052 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5603 u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2757,Z6282,Z2757,Z2757⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),(R (R Z5174 u78 78) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6554,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z4550,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R Z5982 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,Z6766,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4949 u20 20) u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),Z6150,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩,⟨⟨Z925,(R (R Z5081 u20 20) u78 78),Z925,Z925⟩,⟨(R Z1763 u102 102),(R Z5655 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2810,Z6398,Z2810,Z2810⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,(R Z5090 u78 78),Z933,Z933⟩,⟨(R Z1788 u36 36),Z5661,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6410,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4210,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1154,(R (R Z5179 u78 78) u120 120),Z1154,Z1154⟩,⟨Z2179,(R (R Z5824 u103 103) u120 120),Z2179,Z2179⟩,⟨Z3183,Z6564,Z3183,Z3183⟩⟩,⟨⟨Z466,(R (R Z4636 u103 103) u120 120),Z466,Z466⟩,⟨Z1381,(R Z5372 u20 20),Z1381,Z1381⟩,⟨(R u45 Z2333 45),Z5992,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,Z6874,Z3422,Z3422⟩⟩,⟨⟨Z594,Z4960,Z594,Z594⟩,⟨(R u29 Z1506 29),(R Z5524 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2575,Z6162,Z2575,Z2575⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4050 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R (R Z5110 u78 78) u112 112),Z985,Z985⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5698 u112 112) u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2865 u40 40),Z6448,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4296 u20 20) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z5202 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,(R (R Z5850 u60 60) u124 124),Z2209,Z2209⟩,⟨Z3261,Z6600,Z3261,Z3261⟩⟩,⟨⟨(R Z510 u78 78),(R Z4716 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z5419,Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z6028,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z7243,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4999 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5559 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z6214,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4102 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1990,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1990,Z1990⟩,⟨(R Z2995 u124 124),(R Z6480 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z316,(R Z4354 u120 120),Z316,Z316⟩,⟨(R u93 Z1292 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2249,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2249,Z2249⟩,⟨(R (R Z3313 u112 112) u124 124),Z6664,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z548,(R (R Z4912 u78 78) u102 102),Z548,Z548⟩,⟨Z1450,(R (R Z5451 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u113 Z2508 113),Z6074,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7623,Z3545,Z3545⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5032 u103 103) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2708 113),Z6254,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4148 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,(R (R (R (R Z5162 u60 60) u78 78) u102 102) u124 124),Z1119,Z1119⟩,⟨Z2133,(R (R Z5751 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z6524,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4450 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1350,(R (R Z5311 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z5954,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3341,Z6693,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z570 16),Z4931,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3594,Z7789,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5057 u20 20) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5627 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2782 u120 120),Z6350,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z958 u20 20),(R Z5095 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2841,Z6422,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z173 72),(R Z4236 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1160,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1160,Z1160⟩,⟨Z2185,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z2185,Z2185⟩,⟨Z3208,Z6576,Z3208,Z3208⟩⟩,⟨⟨Z480,(R (R Z4664 u60 60) u124 124),Z480,Z480⟩,⟨Z1389,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2337 45),Z6004,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,Z7028,Z3455,Z3455⟩⟩,⟨⟨Z605,Z4964,Z605,Z605⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),(R Z6186 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z5115 u78 78),Z1018,Z1018⟩,⟨(R u100 Z1868 100),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2934 113),(R Z6456 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1210,(R Z5217 u112 112),Z1210,Z1210⟩,⟨Z2223,(R Z5855 u112 112),Z2223,Z2223⟩,⟨Z3267,Z6636,Z3267,Z3267⟩⟩,⟨⟨Z525,(R (R Z4723 u60 60) u124 124),Z525,Z525⟩,⟨Z1425,(R Z5426 u112 112),Z1425,Z1425⟩,⟨(R u109 Z2420 109),Z6038,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3505,Z7285,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z685 16),Z5006,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1569 29),Z5566,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2626,Z6222,Z2626,Z2626⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4112 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1998 u40 40),(R (R Z5735 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2999,(R Z6488 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z322 u8 8),Z4362,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1315,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1315,Z1315⟩,⟨Z2272,Z5879,Z2272,Z2272⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z4917 u78 78) u120 120),Z556,Z556⟩,⟨(R Z1461 u124 124),Z5458,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R Z7671 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z787 16),(R Z5038 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1639,(R Z5589 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2720 113),Z6268,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4168 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R (R Z5166 u78 78) u103 103),Z1138,Z1138⟩,⟨Z2145,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2145,Z2145⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6536,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4534 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R (R Z5324 u20 20) u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2317 109),Z5962,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,Z6700,Z3355,Z3355⟩⟩,⟨⟨Z575,Z4936,Z575,Z575⟩,⟨(R u93 Z1494 93),(R Z5494 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7829,Z3614,Z3614⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5068 u78 78) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1712,Z1712⟩,⟨(R (R Z2786 u102 102) u120 120),Z6366,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R (R Z5099 u60 60) u78 78) u124 124),Z967,Z967⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2847,Z6430,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4244 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1172,(R (R (R (R Z5187 u60 60) u78 78) u120 120) u124 124),Z1172,Z1172⟩,⟨Z2189,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨Z3232,Z6584,Z3232,Z3232⟩⟩,⟨⟨Z499,(R (R Z4696 u112 112) u120 120),Z499,Z499⟩,⟨Z1396,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1396,Z1396⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),Z6012,(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨Z3465,Z7106,Z3465,Z3465⟩⟩,⟨⟨(R Z616 u80 80),Z4972,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5536,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),Z6194,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1025,Z1025⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5718 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2965,(R Z6468 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z268 u8 8),Z4316,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5230 u112 112),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2235,(R (R Z5861 u60 60) u124 124),Z2235,Z2235⟩,⟨Z3274,Z6644,Z3274,Z3274⟩⟩,⟨⟨Z534,(R (R Z4728 u60 60) u124 124),Z534,Z534⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5438 u112 112),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u16 Z2442 16),Z6052,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3531,Z7390,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z729 16),(R Z5022 u102 102),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1583 93),(R Z5572 u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6232,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z5144 u78 78) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2002 u40 40),(R (R Z5740 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3020 u60 60),Z6498,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4390 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1327,(R (R Z5300 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z5902,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3324,Z6680,Z3324,Z3324⟩⟩,⟨⟨Z561,(R Z4921 u20 20),Z561,Z561⟩,⟨(R u29 Z1481 29),Z5462,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2516 113),Z6090,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z7681 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5044 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),(R Z5600 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2749,Z6276,Z2749,Z2749⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z5170 u78 78) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,(R (R Z5809 u102 102) u112 112),Z2152,Z2152⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6548,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4543 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R Z5343 u20 20) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z5974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩,⟨⟨Z579,(R (R Z4944 u20 20) u103 103),Z579,Z579⟩,⟨(R u93 Z1498 93),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),Z6142,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7848,Z3620,Z3620⟩⟩,⟨⟨Z921,(R (R Z5073 u20 20) u78 78),Z921,Z921⟩,⟨(R Z1736 u36 36),(R (R Z5650 u60 60) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2797,Z6382,Z2797,Z2797⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5104 u78 78),Z971,Z971⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5694 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2855,Z6440,Z2855,Z2855⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z4261 u20 20),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1193,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1193,Z1193⟩,⟨Z2199,Z5842,Z2199,Z2199⟩,⟨Z3242,Z6592,Z3242,Z3242⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4709 u60 60) u120 120) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,(R (R Z5413 u20 20) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2385 45),Z6020,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3489,Z7168,Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4976 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),Z6206,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R (R Z5130 u78 78) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5725 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2989,(R Z6476 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z285 72),(R Z4336 u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1267 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2241,(R (R Z5865 u112 112) u120 120),Z2241,Z2241⟩,⟨Z3284,Z6656,Z3284,Z3284⟩⟩,⟨⟨Z543,(R Z4907 u78 78),Z543,Z543⟩,⟨Z1442,Z5443,Z1442,Z1442⟩,⟨(R u49 Z2492 49),Z6062,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3538,Z7558,Z3538,Z3538⟩⟩,⟨⟨(R Z772 u80 80),(R Z5027 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5577 u112 112) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u100 Z2670 100),(R Z6246 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4132 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,(R (R Z5158 u78 78) u102 102),Z1107,Z1107⟩,⟨(R u109 Z2110 109),(R Z5745 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,Z6512,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4411 u60 60) u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1346,(R Z5306 u112 112),Z1346,Z1346⟩,⟨(R u45 Z2304 45),Z5935,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3333,Z6684,Z3333,Z3333⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u93 Z1486 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z6098,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3585,Z7724,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5053 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2759,Z6284,Z2759,Z2759⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4188 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1148,Z1148⟩,⟨Z2170,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2170,Z2170⟩,⟨Z3158,Z6556,Z3158,Z3158⟩⟩,⟨⟨Z455,(R (R Z4608 u102 102) u120 120),Z455,Z455⟩,⟨Z1369,(R (R Z5364 u20 20) u102 102),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R Z5984 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,Z6770,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z583 16),(R Z4951 u20 20),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),Z6152,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩,⟨⟨Z926,(R (R (R (R Z5085 u20 20) u60 60) u78 78) u124 124),Z926,Z926⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨Z2828,(R Z6402 u88 88),Z2828,Z2828⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R Z5091 u78 78),Z934,Z934⟩,⟨(R Z1789 u36 36),Z5662,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6412,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4212,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1155,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1155,Z1155⟩,⟨Z2182,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2182,Z2182⟩,⟨Z3195,Z6566,Z3195,Z3195⟩⟩,⟨⟨Z471,(R (R (R Z4639 u60 60) u103 103) u124 124),Z471,Z471⟩,⟨Z1382,(R (R (R Z5385 u20 20) u102 102) u112 112),Z1382,Z1382⟩,⟨(R u45 Z2334 45),Z5994,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,Z6876,Z3427,Z3427⟩⟩,⟨⟨Z595,(R Z4961 u112 112),Z595,Z595⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),Z6170,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R Z5111 u78 78) u120 120),Z986,Z986⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2895 49),(R Z6450 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z218,(R (R Z4297 u20 20) u120 120),Z218,Z218⟩,⟨(R Z1199 u88 88),(R (R (R Z5205 u20 20) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,(R (R Z5851 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3263,Z6630,Z3263,Z3263⟩⟩,⟨⟨(R Z511 u78 78),(R Z4718 u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,Z5420,Z1414,Z1414⟩,⟨(R u45 Z2396 45),Z6030,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3500,Z7273,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5000,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5560 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2615 113),Z6216,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z5136 u78 78),Z1042,Z1042⟩,⟨Z1994,(R Z5731 u103 103),Z1994,Z1994⟩,⟨(R Z2996 u124 124),(R Z6482 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z319,(R Z4356 u120 120),Z319,Z319⟩,⟨(R u93 Z1293 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2255,Z2255⟩,⟨(R (R Z3314 u112 112) u120 120),Z6666,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z550,(R (R Z4913 u78 78) u103 103),Z550,Z550⟩,⟨Z1451,(R Z5455 u102 102),Z1451,Z1451⟩,⟨(R u113 Z2509 113),Z6076,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7625,Z3546,Z3546⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1624,(R (R Z5584 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2713 113),Z6256,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4156 u78 78) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1120,(R (R Z5163 u78 78) u102 102),Z1120,Z1120⟩,⟨Z2136,(R (R Z5790 u102 102) u103 103),Z2136,Z2136⟩,⟨(R Z3050 u124 124),Z6528,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4492,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1351,(R (R Z5318 u20 20) u102 102),Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z5956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6694,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z572 16),(R Z4933 u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),Z6120,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,Z7793,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5628 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6354 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z5096 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1846 100),(R Z5680 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2842,Z6424,Z2842,Z2842⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),(R Z4240 u120 120),(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1165,(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),Z1165,Z1165⟩,⟨Z2186,(R (R Z5830 u103 103) u112 112),Z2186,Z2186⟩,⟨Z3209,Z6578,Z3209,Z3209⟩⟩,⟨⟨Z483,(R Z4680 u120 120),Z483,Z483⟩,⟨Z1391,(R Z5397 u20 20),Z1391,Z1391⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,Z7029,Z3456,Z3456⟩⟩,⟨⟨Z607,Z4965,Z607,Z607⟩,⟨(R u93 Z1527 93),(R Z5533 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2587 49),(R Z6188 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3671⟩⟩,⟨⟨⟨Z35,(R Z4059 u20 20),Z35,Z35⟩,⟨Z1019,(R (R Z5119 u78 78) u103 103),Z1019,Z1019⟩,⟨(R u45 Z1873 45),(R (R Z5705 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2939 113),(R Z6458 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z247,(R (R (R Z4304 u20 20) u60 60) u124 124),Z247,Z247⟩,⟨Z1216,(R Z5218 u120 120),Z1216,Z1216⟩,⟨Z2224,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2224,Z2224⟩,⟨Z3268,Z6638,Z3268,Z3268⟩⟩,⟨⟨Z528,(R (R Z4724 u60 60) u124 124),Z528,Z528⟩,⟨(R Z1434 u20 20),(R (R Z5428 u60 60) u124 124),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2421 109),Z6040,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,Z7291,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z686 16),(R Z5008 u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1580 93),(R Z5567 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,Z6224,Z2628,Z2628⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5141 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1999 u40 40),Z5737,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3011,(R Z6492 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R Z323 u8 8),Z4364,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1321,(R Z5291 u103 103),Z1321,Z1321⟩,⟨(R u100 Z2277 100),Z5886,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3318,Z6674,Z3318,Z3318⟩⟩,⟨⟨Z557,(R (R (R Z4918 u60 60) u78 78) u124 124),Z557,Z557⟩,⟨(R Z1463 u124 124),(R Z5459 u112 112),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R Z7678 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z5039 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,(R Z5590 u103 103),Z1645,Z1645⟩,⟨Z2734,Z6270,Z2734,Z2734⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4170 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1139,Z1139⟩,⟨Z2147,(R Z5806 u102 102),Z2147,Z2147⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6542,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4536 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,(R Z5325 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2318 109),Z5964,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z6702,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z576 16),(R Z4937 u20 20),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1495 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,Z7835,Z3615,Z3615⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5069 u78 78) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1733 u36 36),(R Z5645 u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2787,Z6368,Z2787,Z2787⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z5100 u78 78),Z968,Z968⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5687,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2849,Z6432,Z2849,Z2849⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R Z4254 u20 20),(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1187,(R (R Z5188 u78 78) u120 120),Z1187,Z1187⟩,⟨Z2191,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2191,Z2191⟩,⟨Z3234,Z6586,Z3234,Z3234⟩⟩,⟨⟨Z500,(R (R (R Z4698 u60 60) u112 112) u124 124),Z500,Z500⟩,⟨Z1400,(R (R (R (R Z5409 u20 20) u60 60) u112 112) u124 124),Z1400,Z1400⟩,⟨Z2382,Z6014,Z2382,Z2382⟩,⟨Z3469,(R Z7117 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R Z617 u80 80),Z4973,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5537 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z6196,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R Z5126 u78 78),Z1029,Z1029⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,⟨(R Z2967 u60 60),(R Z6470 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z269 u8 8),Z4326,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1254,(R Z5231 u120 120),Z1254,Z1254⟩,⟨Z2236,Z5862,Z2236,Z2236⟩,⟨Z3278,Z6646,Z3278,Z3278⟩⟩,⟨⟨Z536,(R Z4904 u78 78),Z536,Z536⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5439 u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u16 Z2454 16),(R Z6054 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3533,Z7394,Z3533,Z3533⟩⟩,⟨⟨Z750,(R Z5023 u102 102),Z750,Z750⟩,⟨(R u93 Z1590 93),(R Z5573 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6238,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,Z3733⟩⟩,⟨⟨⟨Z87,(R (R Z4126 u20 20) u78 78),Z87,Z87⟩,⟨Z1091,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1091,Z1091⟩,⟨Z2003,Z5742,Z2003,Z2003⟩,⟨(R Z3023 u60 60),Z6500,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4392 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1330,(R (R Z5303 u112 112) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2299 45),(R Z5907 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z6681,Z3325,Z3325⟩⟩,⟨⟨Z562,Z4922,Z562,Z562⟩,⟨(R u29 Z1483 29),(R Z5474 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3577,(R Z7684 u88 88),Z3577,Z3577⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5601,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2750,Z6278,Z2750,Z2750⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R (R Z5171 u78 78) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,(R (R Z5810 u102 102) u112 112),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6550,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4544 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R Z5345 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,Z6710,Z3373,Z3373⟩⟩,⟨⟨Z580,(R Z4945 u20 20),Z580,Z580⟩,⟨(R u93 Z1499 93),(R Z5501 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7850,Z3632,Z3632⟩⟩,⟨⟨Z923,(R (R Z5074 u20 20) u78 78),Z923,Z923⟩,⟨(R u100 Z1753 100),(R (R Z5651 u60 60) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2803,Z6386,Z2803,Z2803⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R Z5107 u78 78) u103 103),Z972,Z972⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5695 u60 60) u124 124),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2858,Z6442,Z2858,Z2858⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),(R Z4270 u20 20),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R Z1195 u88 88),(R Z5192 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2203,Z2203⟩,⟨Z3245,Z6594,Z3245,Z3245⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,(R (R Z5414 u20 20) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2386 45),Z6022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4977,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5553 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),Z6208,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4092 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R Z5131 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5726 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2991,(R Z6477 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4340 u103 103),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1281 93),(R Z5263 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2242,Z2242⟩,⟨Z3294,Z6658,Z3294,Z3294⟩⟩,⟨⟨Z544,(R Z4908 u78 78),Z544,Z544⟩,⟨Z1444,Z5448,Z1444,Z1444⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,Z7559,Z3540,Z3540⟩⟩,⟨⟨(R Z773 u80 80),(R Z5029 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6248 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4136 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z5159 u78 78) u102 102),Z1108,Z1108⟩,⟨(R u109 Z2116 109),(R Z5746 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3046 u124 124),Z6514,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4412 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z5939,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩,⟨⟨Z567,(R Z4928 u102 102),Z567,Z567⟩,⟨(R u93 Z1487 93),(R Z5479 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,Z6102,Z2522,Z2522⟩,⟨Z3586,Z7725,Z3586,Z3586⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5054 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5617 u102 102) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,Z6286,Z2769,Z2769⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4190 u20 20),Z141,Z141⟩,⟨Z1149,(R Z5176 u78 78),Z1149,Z1149⟩,⟨Z2176,(R (R Z5819 u103 103) u120 120),Z2176,Z2176⟩,⟨Z3179,Z6558,Z3179,Z3179⟩⟩,⟨⟨Z459,(R Z4616 u102 102),Z459,Z459⟩,⟨Z1370,(R (R Z5368 u20 20) u112 112),Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z5986,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z6809,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z584 16),Z4952,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1503 29),Z5514,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨Z930,(R (R Z5087 u20 20) u78 78),Z930,Z930⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2831,(R Z6404 u88 88),Z2831,Z2831⟩,Z3857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28313 ok28313)
