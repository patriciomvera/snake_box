import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 9076590807967389319204) (lf 57349)) (node (lf 7181033515) (lf 9298023790048298139676) (lf 7181033515) (lf 7181033515)) (node (lf 126458200129735) (lf 9372026949020989390894) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175145189) (lf 1130533259983028262) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 3342681) (lf 8560172052492199690288) (lf 13624270987)) (node (lf 1369155863667154990) (lf 7822284265248361283614) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16174948557) (lf 7896107289032050409536) (lf 16174948557) (lf 16174948557)) (node (lf 70926084186217) (lf 1130538760359821392) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980840616371656237060) (lf 6641539518842936737816) (lf 8781713136357328388164) (lf 83418980840616371656237060)) (node (lf 135801968418967) (lf 131953610063926) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007691) (lf 9372081013107238862932) (lf 1007691) (lf 1007691)) (node (lf 69826975260727) (lf 7305649321597894688782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416393365) (lf 9372026936926361485336) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 9371765739143089799212) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 891797948303196180) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 9076897043945958047764) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 9076680879959936892964) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 7896161312436369653788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 9371846808334429126708) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 1130533260654116912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119757) (lf 3309933) (lf 9445669811227397324848) (lf 11611119757)) (node (lf 12148170899) (lf 139648580960286) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 9371900858127027437632) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363561) (lf 1153059509154873452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 9445777909713082318918) (lf 6641530511650192507012)) (node (lf 1405158271937314840) (lf 131954818023496) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9224371956932425629850) (lf 891797947766325260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 8560117990604973473806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9298077842039919706156) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 792718756635082774) (lf 7047258149) (lf 7047258149)) (node (lf 17249067233) (lf 7305703369191469744150) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 8781695104366632828964) (lf 1543626759)) (node (lf 8707709976289488486564) (lf 123155906297886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1153059505665212472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 3449251) (lf 9445615772429915291704) (lf 10671480967)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151127) (lf 116561923440716) (lf 5839151127) (lf 5839151127)) (node (lf 9445818464107210014896) (lf 7674584201973245181964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100615582834835) (lf 7379508360984463310872) (lf 8781713156148537688168) (lf 100615582834835)) (node (lf 1564861) (lf 117661971955796) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 698140415144149006) (lf 14832803997) (lf 14832803997)) (node (lf 140753864818872) (lf 7674584206371291693076) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6510092313) (lf 94568469331996) (lf 6510092313) (lf 6510092313)) (node (lf 141300197695665) (lf 100067235512366) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 792723704772952100) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 7674737329858134196246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253511) (lf 3260743) (lf 7674737338654227218470) (lf 1253511)) (node (lf 131403384971407) (lf 7895990176750040891422) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9371864823832450269238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374758) (lf 1130517868967493702) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 5829873772398985314328) (lf 9445804923614265196600) (lf 1543675923)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 117661971955796) (lf 5839167513) (lf 5839167513)) (node (lf 13724936101522781798484) (lf 8707745985290935238668) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7896026205551489900690) (lf 7896107267041817853976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 1130531059349127182) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653533) (lf 7305793440084505690132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1026919682631049348) (lf 7822230220953321111580) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377215173) (lf 9298077843139431333934) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 7674674287159932289060) (lf 155655)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 126458200121478) (lf 8855256909476329340980) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449976939) (lf 1130538757541249062) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 3514795) (lf 9076680886557006659632) (lf 42334217805837)) (node (lf 132503030849709) (lf 109961766567966) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 7896125303430559924288) (lf 16175079633) (lf 16175079633)) (node (lf 70926084186161) (lf 1062977065811017832) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339626131) (lf 7895918115857467949080) (lf 9076870048736472842308) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1572928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 698139315498287116) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386258998) (lf 8781388847497343172622) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1286299) (lf 6641539521041959993372) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 7822284272944942678060) (lf 16980091037) (lf 16980091037)) (node (lf 1594336947366314084) (lf 1044920335634071572) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 70927023841377) (lf 6789140491931134230550) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 8707755005684329529380) (lf 4630814725)) (node (lf 130304007577771) (lf 9298239962830412316700) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 9298077846437966217268) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630956) (lf 1107982275759226928) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112710479093893) (lf 3375473) (lf 9445777897618454413360) (lf 112710479093893)) (node (lf 16308920467) (lf 8855401012569777553438) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9371909865326282195008) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363505) (lf 1130538762775740532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957683957892) (lf 7084324427007554584600) (lf 9445795924111591833670) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 116561923440716) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1044920335097200652) (lf 6510321693) (lf 6510321693)) (node (lf 17249001705) (lf 8560226076996030562318) (lf 17249001705) (lf 17249001705))) (node (node (lf 999903581552459926) (lf 1277980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 138550008840236) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130511268676403222) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 9002803823975835500566) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 9076861023945032040484) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 6641602572536254922782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 7822284278442500816950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 1130517868833275972) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171597) (lf 3391869) (lf 8781541992974418231352) (lf 1171597)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 139651667968076) (lf 7986667543) (lf 7986667543)) (node (lf 9445818463007429755056) (lf 6789194529629104635916) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118208171548823) (lf 7379517368183718068248) (lf 9445804950002544263272) (lf 118208171548823)) (node (lf 2056381) (lf 139652204838996) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 747682759824424974) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 9076536755975767752724) (lf 2072827) (lf 2072827))) (node (node (lf 1315079681447600132) (lf 8855211860285916020764) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1153027620231151792) (lf 9371765740242601426990) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 1130511269615927332) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 8781587010278994346006) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646725) (lf 3490125) (lf 9003074048749571244070) (lf 1646725)) (node (lf 8781505959783715651750) (lf 98966650126366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 138550679928886) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341934) (lf 1130533262130511942) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 6641530511643681980440) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256201) (lf 131955757547606) (lf 6510256201) (lf 6510256201)) (node (lf 16980549875) (lf 8707800028486463782924) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 9298077831044803428376) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 794705) (lf 1130534357884059662) (lf 794705) (lf 794705)) (node (lf 9445872513899808129212) (lf 8781532965983954173972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324114368627269638) (lf 7527091322972686172188) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 954875284611965060) (lf 123156980039726) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577781927) (lf 792724804284579878) (lf 16577781927) (lf 16577781927)) (node (lf 3260687) (lf 8707610890496253411364) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9076626836764408348708) (lf 1138821)) (node (lf 24741897609229) (lf 9298077833243826683932) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1130511270421233712) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3211625) (lf 8707755012281399296048) (lf 10537246859)) (node (lf 12953460909) (lf 7896125284738862252062) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 123158187999296) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 1130537662458789992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339658901) (lf 98966247473176) (lf 8707800060372300988486) (lf 99516339658901)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 747682759690207244) (lf 1827019) (lf 1827019)) (node (lf 16577880279) (lf 9445480641351349747726) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1071941933398343700) (lf 1925351) (lf 1925351)) (node (lf 70927023611969) (lf 8560027923010472411158) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1613957) (lf 3359031) (lf 9445624768634053771300) (lf 1613957)) (node (lf 97318390243469) (lf 98966650126366) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 138550545711156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873069) (lf 1130512370469748792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750411) (lf 3195253) (lf 9445795912016963928112) (lf 25840603750411)) (node (lf 64325255864371) (lf 9372080983420424912926) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 112163608428616) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 6051198665889813790732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47830836387863) (lf 7895981166252251250712) (lf 8707908152260916215888) (lf 47830836387863)) (node (lf 12416622745) (lf 138552156323916) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 1071941932861472780) (lf 8389369933) (lf 8389369933)) (node (lf 17248985273) (lf 9445804900524521013262) (lf 17248985273) (lf 17248985273))) (node (node (lf 4362330141) (lf 131951865233436) (lf 4362330141) (lf 4362330141)) (node (lf 17114325151) (lf 8855401020266358947884) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1130531059885998102) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 8707691947592964833302) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1368199) (lf 3195205) (lf 8560081975002093977638) (lf 1368199)) (node (lf 61026184060943) (lf 7822194193255813709854) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 9371810780636921724982) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1130533261996294212) (lf 1957999) (lf 1957999))) (node (node (lf 1712271) (lf 3506557) (lf 9445669815625443835960) (lf 1712271)) (node (lf 6936804533563976614036) (lf 112161863598126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 9298113888429124780108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 8560081960708442816524) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 105563317338136) (lf 9445831973799331790956) (lf 100615985488019)) (node (lf 2056383) (lf 131956428636256) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130504671069667342) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 8560081965106489327636) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599370608644) (lf 7527055294175667142684) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 46734412161093) (lf 7822284274044454305838) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 936838892849070116) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 8781695096670051434518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 3293521) (lf 7305739412282139934768) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7084369466302363254814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 8855401025763917086774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926084202605) (lf 1130538759688732742) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29138736029715) (lf 85772107743256) (lf 8560226106682844512324) (lf 29138736029715)) (node (lf 93696104730988573316399126) (lf 138550545711156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634376) (lf 138554572243056) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16980549845) (lf 9445795892225754628108) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410071) (lf 131951596797976) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 738675560972320788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747966) (lf 8781541973183208931348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 127005875364007) (lf 9371765730346996776988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7896161322331974303790) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1130511269750145062) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162391) (lf 6789194542823244169252) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 8560172045895129923620) (lf 1204363)) (node (lf 59926403915789) (lf 123155772080156) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 7822320306140008218676) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 3342697) (lf 9445624775231123537968) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 116558836432926) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 7896161332227578953792) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279994892218925104) (lf 1130534364192292972) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136316053) (lf 112160387203096) (lf 9445669823322025230406) (lf 117110136316053)) (node (lf 35737953542169) (lf 1638472) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 828747552983023628) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 8707655914397899292686) (lf 17114783927) (lf 17114783927))) (node (node (lf 990878240020267148) (lf 9371657643955939688476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 112161729380396) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1153059503249293332) (lf 1876069) (lf 1876069)) (node (lf 17249067261) (lf 9076536757075279380502) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 9002947946860493013028) (lf 11074183301)) (node (lf 130304007577741) (lf 112160789856286) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656552321162) (lf 8855401024664405458996) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057823917) (lf 1130534360702631992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215997190170861574) (lf 3252619) (lf 7674728341350577111096) (lf 1215997190170861574)) (node (lf 64325255864357) (lf 105564659515436) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 123158724870216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419314353) (lf 6493992581253686394892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517438318590189256710) (lf 7895990173451506008088) (lf 9445795929609149972560) (lf 84023517438318590189256710)) (node (lf 499755) (lf 1835104) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 1107970729880502284) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913526968) (lf 6493992585651732906004) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6510092319) (lf 6715389547731715719196) (lf 6510092319) (lf 6510092319)) (node (lf 70922862534705) (lf 98967723868206) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676933) (lf 1130538756467507222) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 7674728322658879438870) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 9445561719338782097446) (lf 13355835527)) (node (lf 97318524510351) (lf 9297933719155262193694) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 9298059833138968330294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 1130538759554515012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202701) (lf 3408255) (lf 8781713129760258621496) (lf 14027202701)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 9298122895628379537484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 8560117989505461846028) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 8855301930079440338968) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 139654083887216) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1130512367651176462) (lf 17114603743) (lf 17114603743)) (node (lf 114852675792889672658288700) (lf 8560117993903508357140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98967590576260) (lf 9297942725255005323292) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953940565910847266820) (lf 112161863598126) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 9445795897723312766998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 8781478938181588418608) (lf 9597722763)) (node (lf 62126769446959) (lf 8855256897381701435422) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 9372026953419035902006) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1062963871671484496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 8855139800492854706200) (lf 9445669822222513602628) (lf 46732801187861)) (node (lf 135802505339063) (lf 112162400469046) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549291054011318296) (lf 9298122900026426048596) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16443416757) (lf 6125057700878335901710) (lf 16443416757) (lf 16443416757))) (node (node (lf 466969) (lf 8855392002071987912728) (lf 466969) (lf 466969)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 1130500273425743892) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358953199) (lf 8707908119275567382548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 126456052375686) (lf 7822284264148849655836) (lf 126456052375686) (lf 126456052375686)) (node (lf 12027736550504451858438) (lf 8855401021365870575662) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1621357445551784008) (lf 1130517866820010022) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3473693) (lf 8560081973902582349860) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9445525689442251440164) (lf 90117)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 117661167575174) (lf 9372080992216517935150) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638241481) (lf 1071947981182058534) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624500363) (lf 3359067) (lf 8707746005082144538672) (lf 13624500363)) (node (lf 1369155863667154988) (lf 7896071241543333707806) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132506252353737) (lf 9371846814931498893376) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1153035862406725659) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 7084261376612771282968) (lf 9003074065242245660740) (lf 86321931657363)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 9298239994716249522262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65428660084791) (lf 7674584203072756809742) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101165338640532) (lf 9372080980121890029592) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 1130512368053829652) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 9445831925420820168724) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 9445615761434799013924) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 8855392004271011168284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 112162266251316) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 1071953478740197424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758603405) (lf 3162479) (lf 8707908134668730171440) (lf 13758603405)) (node (lf 16308936883) (lf 8855392005370522796062) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 8265105220901695832128) (lf 7852433429) (lf 7852433429)) (node (lf 132507192074449) (lf 1130537662861443182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 8781713137456840015942) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 138551887888456) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130512367516958732) (lf 6510321749) (lf 6510321749)) (node (lf 17249001717) (lf 8781532962685419290638) (lf 17249001717) (lf 17249001717))) (node (node (lf 2080563215) (lf 105563585773596) (lf 2080563215) (lf 2080563215)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1130500273559961622) (lf 7852630117) (lf 7852630117)) (node (lf 17249067201) (lf 8560081966206000955414) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9003056033251550101540) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 131951999451166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 7379562420672666271798) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 891820488761327684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 3187075) (lf 7674737348549831868472) (lf 11745222791)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376054807) (lf 117661435084876) (lf 6376054807) (lf 6376054807)) (node (lf 8892402629997261095088) (lf 8560027917512914272268) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 98966247473176) (lf 9076861061328427384936) (lf 118207768879251)) (node (lf 1548467) (lf 123159530176596) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 8560027921910960783380) (lf 2056315) (lf 2056315))) (node (node (lf 1297089473536049176) (lf 7822194192156302082076) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 869299194305118384) (lf 7896026214343152943150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 1130500274499485732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 8560181045397803286550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646727) (lf 3293511) (lf 8781541983078813581350) (lf 1646727)) (node (lf 131403384938639) (lf 8855220868584682405918) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 116560447045686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372026984762366017710) (lf 1044943975603830854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 85772107743256) (lf 9445831945212029468728) (lf 10134659219)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 131955623329876) (lf 6510272585) (lf 6510272585)) (node (lf 13724936101522781667380) (lf 8781532961585907662860) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7896026202252887867526) (lf 9371846792941266337816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 95669054717996) (lf 4362575925) (lf 4362575925)) (node (lf 1144037465621446814) (lf 1062934733740933134) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131228) (lf 7674728321559367811092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 7896017197248293535772) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9371864819434403758126) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 8560118002699601379364) (lf 155659)) (node (lf 15772016811) (lf 7822338307344378200092) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1153059504457252902) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 9445615768031868780592) (lf 9887652997285959254020)) (node (lf 12953460911) (lf 7896107270340352737310) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898653896) (lf 9371864829330008408128) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722499121) (lf 1130533264412213352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670547) (lf 8264852997332330070040) (lf 9445804930211334963268) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130484879725854732) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 9002749776382260445198) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302683) (lf 7084261378811794538524) (lf 1302683) (lf 1302683)) (node (lf 9298023808193998979228) (lf 7896071249239915102252) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581)) (node (lf 70927023841345) (lf 7231862349700968775702) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155205) (lf 3391797) (lf 8781541981979301953572) (lf 1155205)) (node (lf 130303739125925) (lf 9372080982320913285148) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 9371864822732938641460) (lf 14027399365) (lf 14027399365)) (node (lf 110016382146554406048989228) (lf 1130538758212337712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 3408241) (lf 8781713125362212110384) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 9298122870339612098590) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 117112149942421) (lf 9298239982621621616704) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 1153059509691744372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309060) (lf 7379472332187444281368) (lf 9076870049835984470086) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 117661435084876) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 1130531059214909452) (lf 6241820749) (lf 6241820749)) (node (lf 17249001657) (lf 8781695092272004923406) (lf 17249001657) (lf 17249001657))) (node (node (lf 999903581552459918) (lf 116558702215196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 139649520484396) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1130512368188047382) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 9076590800270807924758) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 9445795905419894161444) (lf 4765048839)) (node (lf 1433647) (lf 7084324430306089467934) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7896071254737473241142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1044942876092203076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879440525) (lf 3416479) (lf 9445624779629170049080) (lf 11879440525)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 7896161338824648720460) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 7231916387398939181068) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 100065759117336) (lf 9076870070726705397868) (lf 100615582834823)) (node (lf 1564851) (lf 123159664394326) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1130494775464869902) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 9445471637450629873684) (lf 2089211) (lf 2089211))) (node (node (lf 1315106070263595045) (lf 9297933718055750565916) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1153027620231119024) (lf 7379562416274619760686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 891802896575283236) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 9076734915458884042774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135173) (lf 3178833) (lf 9076861025044543668262) (lf 13490135173)) (node (lf 8781442908838841073806) (lf 8264952079822667284510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 139650191573046) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712696983726) (lf 1071965573368102982) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 6715317487938654404632) (lf 8781541999571487998020) (lf 14161207443)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256153) (lf 138552827412566) (lf 6510256153) (lf 6510256153)) (node (lf 16443662549) (lf 9445777877827245113356) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910037) (lf 116558433779736) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 1056865) (lf 1130538755930636302) (lf 1056865) (lf 1056865)) (node (lf 9335178535360133824700) (lf 7674737328758622568468) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1324114369164140550) (lf 100066027552796) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026932878649892996) (lf 131953073193006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 1130500274633703462) (lf 15503777959) (lf 15503777959)) (node (lf 3293455) (lf 9002758795676143108132) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 9445561718239270469668) (lf 1204357)) (node (lf 26941055082509) (lf 9371864809538799108124) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 8265006135112823734324) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 891809493645049904) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3228009) (lf 8781541988576371720240) (lf 11610988683)) (node (lf 132504104607917) (lf 8855355976573503766558) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 131954281152576) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 1130538761970434152) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117108525703317) (lf 100065759117336) (lf 8781587036667273412678) (lf 117108525703317)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1130494775330652172) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 7231916388498450808846) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329101) (lf 8264852999531353325596) (lf 1946329101) (lf 1946329101)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1130534358286712852) (lf 1990887) (lf 1990887)) (node (lf 70926889525345) (lf 8707601875600417259542) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 130304007577765) (lf 100066161770526) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1130517868027969592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9003083061446384140336) (lf 9961448981879698046982)) (node (lf 29140480991253) (lf 95669054717996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 7822338331533634011208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347153) (lf 6493920523659648335884) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47832447000599) (lf 8264916047727113371672) (lf 8781695128555888640080) (lf 47832447000599)) (node (lf 12953526425) (lf 139651667968076) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 1130534357749841932) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 6051207677487115059220) (lf 16443580601) (lf 16443580601))) (node (node (lf 6509813789) (lf 138548935098396) (lf 6509813789) (lf 6509813789)) (node (lf 9371810785588483047582) (lf 9298122878036193493036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 1062934734277804054) (lf 15638241477) (lf 15638241477)) (node (lf 141304224555201) (lf 8781478923887937257494) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8707655927592038826022) (lf 1630343)) (node (lf 61026049810471) (lf 7895981169550786134046) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 109963377180726) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 1071964473856475204) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027202703) (lf 3539325) (lf 8707908139066776682552) (lf 14027202703)) (node (lf 9002857885867424759972) (lf 1425454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 9371900864724097204300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 9445525676248111906828) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 7822284261949826400280) (lf 9445831974898843418734) (lf 118208171532435)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 882790748645785614) (lf 6376054815) (lf 6376054815)) (node (lf 70926889558125) (lf 8781442893991406600212) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115726917) (lf 7896071250339426730030) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7986798663) (lf 936838890701586468) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 9076843001849941131286) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 3342673) (lf 7674674293757002055728) (lf 1006739467)) (node (lf 1450033) (lf 7527091324072197799966) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082760) (lf 9298122883533751631926) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946257) (lf 1153059506604736582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 7822122132363240767512) (lf 8707800059272789360708) (lf 29139004497941)) (node (lf 101717107957911) (lf 139650057355316) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054145634328) (lf 139654083887216) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 6051198666989325418510) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 138548666662936) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 1130493676355878932) (lf 123709958095056) (lf 123709958095056)) (node (lf 115457138711704186634616894) (lf 8560226080294565445652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100067236438150) (lf 7379562406379015110684) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468229559387750471) (lf 8855392014166615818286) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13282160193960349040712) (lf 891803996086911014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277079) (lf 7231916400593078714404) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 80273610948740) (lf 3375405) (lf 8707745998485074772004) (lf 80273610948740)) (node (lf 90673421238059478307651620) (lf 131951865233436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 8265042163909842763828) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 1044931880975925296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537246853) (lf 3178861) (lf 8560226095687728234544) (lf 10537246853)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1130537662727225452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 1245208) (lf 8707908146763358076998) (lf 99516339626117)) (node (lf 11511056563710617616408) (lf 116561655005256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728667) (lf 1130504670935449612) (lf 1728667) (lf 1728667)) (node (lf 16577781975) (lf 8781442890692871716878) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873428) (lf 94568469331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 7822338316140471222316) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1130493676490096662) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 9445471638550141501462) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 9076734923155465437220) (lf 13221666949)) (node (lf 130304812884133) (lf 1294366) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9298122882434240004148) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1130537659237564472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879698046982) (lf 3277175) (lf 8560172056890246201400) (lf 9961448981879698046982)) (node (lf 64325255864341) (lf 109962706092076) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 7896161336625625464904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 6789140486433576091660) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 8264925054926368129048) (lf 9003083079038570184784) (lf 84023517546404981246148614)) (node (lf 516139) (lf 1966192) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 1130538755796418572) (lf 15101304989) (lf 15101304989)) (node (lf 140753999134904) (lf 6789140490831622602772) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 4362313753) (lf 7084324429206577840156) (lf 4362313753) (lf 4362313753)) (node (lf 8657575993) (lf 7896017207143898185774) (lf 8657575993) (lf 8657575993)) (node (lf 15906676901) (lf 1153059503383511062) (lf 15906676901) (lf 15906676901)) (node (lf 141303419248833) (lf 8560172038198548529174) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8707745999584586399782) (lf 11208417415)) (node (lf 105015240155303) (lf 9371720695450234617886) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 1153029267149291588) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1712305) (lf 3441023) (lf 9003074058645175894072) (lf 1712305)) (node (lf 9002857885867424645268) (lf 138550143057966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 9371909871923351961676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 8707691942095406694412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 9298023787849274884120) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 139654889193596) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 936833944174329870) (lf 15101321375) (lf 15101321375)) (node (lf 114852675792889672121417788) (lf 8707691946493453205524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125356406571173) (lf 9371729701549977747484) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565911115702276) (lf 7822338317239982850094) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 9445831926520331796502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11476770955) (lf 3227993) (lf 9445561724836340236336) (lf 11476770955)) (node (lf 62126769446957) (lf 9371765731446508404766) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 9372080996614564446262) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 1130533262801600592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980732527781374738436) (lf 9297861658262689251352) (lf 8707908145663846449220) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1490998) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 9371909876321398472788) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 6493992582353198022670) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893333) (lf 9371900836136794882072) (lf 10268893333) (lf 10268893333)) (node (lf 12953559197) (lf 100067101294636) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652176) (lf 1130504671472320532) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881521099734106334) (lf 8781695095570539806740) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1035927981531652230) (lf 7896071240443822080028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468229559387742214) (lf 9298122879135705120814) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175145191) (lf 1044926383417786406) (lf 16175145191) (lf 16175145191)) (node (lf 3490077) (lf 8707655926492527198244) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7231952429390097743908) (lf 155653)) (node (lf 11611234443) (lf 7896107269240841109532) (lf 11611234443) (lf 11611234443)) (node (lf 126457260597382) (lf 100067638165556) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175145161) (lf 1130534359494672422) (lf 16175145161) (lf 16175145161))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 8781532981377116962864) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 8265006123018195828766) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 112163071557696) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 1153035864219058256) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190675) (lf 86871619387416) (lf 9076861041537218084932) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 9372081028500401651824) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 86871887822876) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 7527136367765052981292) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 936833944576983060) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 6125057705276382412822) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 7674737337554715590692) (lf 2483200005)) (node (lf 97318390292645) (lf 8855401011470265925660) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 7822338320538517733428) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 1130534360165761072) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758734477) (lf 3285391) (lf 8781695110963702595632) (lf 13758734477)) (node (lf 12282388627) (lf 9298113863140357341214) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 8855401031261475225664) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1130538762373087342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957885309074) (lf 138548666662936) (lf 9003074066341757288518) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 139651399532616) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 936833944040112140) (lf 6510321741) (lf 6510321741)) (node (lf 16577896681) (lf 7674737325460087685134) (lf 16577896681) (lf 16577896681))) (node (node (lf 855771350710796430) (lf 109961632350236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 117659287601196) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 1130504671606538262) (lf 7315693637) (lf 7315693637)) (node (lf 141304358904001) (lf 8707655918795945803798) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 9076843009546522525732) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 139648580960286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 7527136373262611120182) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 1130512371275055172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 3219847) (lf 8560181064089500958776) (lf 11745353871)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 123158993305676) (lf 7986667591) (lf 7986667591)) (node (lf 9445818464107209818288) (lf 8781388846397831544844) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421443301511) (lf 7896017195049270280216) (lf 9445795942803289505896) (lf 87421443301511)) (node (lf 1548459) (lf 131955623329876) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 738675560569667598) (lf 14832738461) (lf 14832738461)) (node (lf 1024123) (lf 8707601874500905631764) (lf 1024123) (lf 1024123))) (node (node (lf 1297089473536032792) (lf 7895981168451274506268) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9445602264933595545776) (lf 8855256906177794457646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1130504672546062372) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 8781541974282720559126) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13490135175) (lf 3342663) (lf 9445624769733565399078) (lf 13490135175)) (node (lf 131404458745999) (lf 9297942726354516951070) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 6346382606463792283672) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 139652204838996) (lf 6510272537) (lf 6510272537)) (node (lf 13724904574675183108148) (lf 8707754992490189996044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900678) (lf 112160387203096) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130533258372415502) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8560172037099036901396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540203047) (lf 8264952078723155656732) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 7674593222366639472676) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1161938600137375748) (lf 3326245) (lf 8707691955289546227748) (lf 1161938600137375748)) (node (lf 1053937981860438154) (lf 7896125283639350624284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535120453701) (lf 105565196386356) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1130504673351368752) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 7674737344151785357360) (lf 9887797112474035109892)) (node (lf 132504104607919) (lf 112160789856286) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 1071984265065775208) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136283283) (lf 94568200896536) (lf 9445831951809099235396) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 738675560435449868) (lf 1810587) (lf 1810587)) (node (lf 13798732086115580952630) (lf 9076536752677232869390) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1269907) (lf 86871887822876) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1062934734143586324) (lf 1925349) (lf 1925349)) (node (lf 70927023743073) (lf 7305649325995941199894) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1220741) (lf 3424565) (lf 9002902910864219226148) (lf 1220741)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 117659824472116) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091627) (lf 1153059505128341552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 9003074054247129382960) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9298239963929923944478) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 9372026958916594040896) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 1153059509825962102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 7527046284777389129752) (lf 9445804931310846591046) (lf 1237015)) (node (lf 106115288703129) (lf 123158993305676) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1062934733606715404) (lf 8389369941) (lf 8389369941)) (node (lf 16577798329) (lf 9445777878926756741134) (lf 16577798329) (lf 16577798329))) (node (node (lf 8191210140077751713934) (lf 117658213859356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 936833944711200790) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 7674674279463350894614) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1171591) (lf 3547567) (lf 9076870031144286797860) (lf 1171591)) (node (lf 26941189316623) (lf 7527046288075924013086) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 8855301946572114755638) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 1130531062973005892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026924173) (lf 3441021) (lf 8560226100085774745656) (lf 14026924173)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 8265096220299510841420) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 7305703363693911605260) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 7896026202248525037592) (lf 9445804952201567518828) (lf 118207768879239)) (node (lf 1564843) (lf 131955757547606) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 792718756098211854) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 8781397857995132813332) (lf 2056435) (lf 2056435))) (node (node (lf 1315106069726666756) (lf 9371720694350722990108) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620096901296) (lf 7527136368864564609070) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 1130512369127571492) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 9445669796933746163734) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646745) (lf 3211601) (lf 9445804913718660546598) (lf 1646745)) (node (lf 8781505959783715651726) (lf 8855247890182446678046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 7896161326730020814902) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 7084252369413516525592) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704851481) (lf 139652339056726) (lf 5704851481) (lf 5704851481)) (node (lf 16443662517) (lf 8781713105571002810380) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825410071) (lf 117657945423896) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490641) (lf 1153059502846640142) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089087) (lf 8560181044298291658772) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912193109417990) (lf 7896026204447548293148) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276696404100) (lf 138550143057966) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1908841) (lf 1130504672680280102) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 9076545771971115532324) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 7305793448880598712356) (lf 1138823)) (node (lf 59926672416805) (lf 116558702215196) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 9298023803242437673012) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 1130512369932877872) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3260777) (lf 9002902917461288992816) (lf 13758472331)) (node (lf 16174686381) (lf 9298077834343338311710) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 138551351017536) (lf 16309215443) (lf 16309215443)) (node (lf 111225344864161882050265136) (lf 1153059508886437992) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 9002947965552190685254) (lf 99516071190661)) (node (lf 31339772813337) (lf 139650862661696) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 792718755963994124) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 7305703364793423233038) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663780156267462668) (lf 8855148809891132719132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130537656821645332) (lf 1990891) (lf 1990891)) (node (lf 70926889525313) (lf 8781388851895389683734) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 103915728511117) (lf 105563719991326) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 8855392017465150701620) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1130531062167699512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1215988393071165446) (lf 3309941) (lf 9445804919216218685488) (lf 1215988393071165446)) (node (lf 64324987412517) (lf 98967589650476) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 9371864833728054919240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347121) (lf 6051207673089068548108) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 47832447049751) (lf 7084333434206809341976) (lf 8781713142954398154832) (lf 47832447049751)) (node (lf 864792845495992472) (lf 1736788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 1098963530625744908) (lf 15101305045) (lf 15101305045)) (node (lf 17248886969) (lf 8781325800401094754324) (lf 17248886969) (lf 17248886969))) (node (node (lf 4362330137) (lf 139648446742556) (lf 4362330137) (lf 4362330137)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 9445561710542689075222) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 8781442903887011250214) (lf 10134610055)) (node (lf 61026049777679) (lf 8264916051025648255006) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7896107283534492270646) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 1130534361507938372) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1450125) (lf 3359103) (lf 8781695115361749106744) (lf 1450125)) (node (lf 9002857885867424759956) (lf 116559910174766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 8265105227498765598796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 7896071238244798824472) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 139653010145376) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130511268139532302) (lf 8523603999) (lf 8523603999)) (node (lf 114852675792889672658419804) (lf 7231952420594004721684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125906229502117) (lf 7895990175650529263644) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918762827780) (lf 9371810776238875213870) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986798631) (lf 1130517866685792292) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 9003074039953478221846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885804043) (lf 3424597) (lf 8560118009296671146032) (lf 2885804043)) (node (lf 35737416622125) (lf 100066161770526) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 9371909859828724056118) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946225) (lf 1044949473161969744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 7895909108658213191704) (lf 8781587035567761784900) (lf 46731190542357)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549285556453179416) (lf 139654889193596) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16443547861) (lf 8781316789903305113614) (lf 16443547861) (lf 16443547861))) (node (node (lf 204821) (lf 139648178307096) (lf 204821) (lf 204821)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 1130494775867523092) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186097745982) (lf 8781587009179482718228) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 126456052433063) (lf 7527136358968959959068) (lf 126456052433063) (lf 126456052433063)) (node (lf 1468220762355195910) (lf 9298113871936450363438) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1621353597059760200) (lf 1130512369261789222) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3326231) (lf 7305703376888051138596) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 8781532974780047196196) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 138548935098396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028805) (lf 8855337974269622157364) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478797) (lf 1130531061630828592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11610988677) (lf 3195245) (lf 8707800048277673082928) (lf 11610988677)) (node (lf 3691421747) (lf 131951999451166) (lf 3691421747) (lf 3691421747)) (node (lf 6241820693) (lf 8855392024062220468288) (lf 6241820693) (lf 6241820693)) (node (lf 141303419363565) (lf 1108015261108060268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670533) (lf 116558433779736) (lf 8781695123058330501190) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 117661166649416) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056395) (lf 882790748511567884) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 9445525677347623534606) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873420) (lf 95667980976156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 7896125292435443646508) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 747682760361295894) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002305) (lf 8560036930209727168534) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 9445669804630327558180) (lf 13221798021)) (node (lf 130303739076749) (lf 116558836432926) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 1130538758749208632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480971) (lf 3309943) (lf 8707746009480191049784) (lf 10671480971)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 8855392028460266979400) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419117745) (lf 7231862344203410636812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84023517546408279848181766) (lf 6715425574329711493144) (lf 9445804936808404729936) (lf 84023517546408279848181766)) (node (lf 417835) (lf 2064508) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1153006726154289164) (lf 14832804045) (lf 14832804045)) (node (lf 135256306679992) (lf 7231862348601457147924) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6509797401) (lf 7379472334386467536924) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 9371756733043346669614) (lf 8657575985) (lf 8657575985)) (node (lf 16443547845) (lf 747687708499165220) (lf 16443547845) (lf 16443547845)) (node (lf 9482770506746634698944) (lf 8707745990788493377558) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8781532975879558823974) (lf 13355901063)) (node (lf 97318524477583) (lf 95668115193886) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 7896125297933001785398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 1153059506470518852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114361021612172) (lf 3473791) (lf 9076861034940148318264) (lf 114361021612172)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 9372026965513663807564) (lf 6510272597) (lf 6510272597)) (node (lf 68727329300533) (lf 9445561705045130936332) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056347) (lf 6715398563727063498796) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1130517865209397262) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 8781478922788425629716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125355869642884) (lf 7084360458003596869660) (lf 125355869642884) (lf 125355869642884)) (node (lf 117111747322053) (lf 7896125293534955274286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624254603) (lf 3277145) (lf 7305793455477668479024) (lf 13624254603)) (node (lf 11216124835161333678124) (lf 7527136360068471586846) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432137) (lf 109964048269376) (lf 14027432137) (lf 14027432137)) (node (lf 70926084202545) (lf 1130534362313244752) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840616371656237074) (lf 86871619387416) (lf 8781695121958818873412) (lf 83418980840616371656237074)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 9298239993616737894484) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 6789140487533087719438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462613) (lf 8265105198911463276568) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 7896026213243641315372) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 882790749048438804) (lf 843877) (lf 843877)) (node (lf 9445881521099734106302) (lf 9076861015148939018260) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1130531060959739942) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522845) (lf 8781442902787499622436) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 7305739405685070168100) (lf 90119)) (node (lf 15772000427) (lf 8265042150715703230492) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789254) (lf 7896026217641687826484) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110461640) (lf 1130537658029604902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3318163) (lf 9002893910262034235440) (lf 1155085)) (node (lf 11879702701) (lf 8855301933377975222302) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 7822338327135587500096) (lf 16174948553) (lf 16174948553)) (node (lf 70926084186193) (lf 1153059507275825232) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108257235091) (lf 7822131139562495524888) (lf 9445795923012080205892) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 698136016963354636) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390102) (lf 8707601871202370748430) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 253979) (lf 6346391615862070296604) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 105564659515436) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 1130517865612050452) (lf 942187) (lf 942187)) (node (lf 70927023841393) (lf 6493992586751244533782) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 8560181053094384680996) (lf 4630683653)) (node (lf 97318390292621) (lf 9298122869240100470812) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 8855355988668131672116) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623630630988) (lf 1130537658700693552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95118293049477) (lf 3309935) (lf 9076843016143592292400) (lf 95118293049477)) (node (lf 16308953267) (lf 9371900839435329765406) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 9298122889031309770816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363537) (lf 1153059509289091182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230218758660702340) (lf 139648178307096) (lf 9076861042636729712710) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 1671244) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 1130517865075179532) (lf 8389402717) (lf 8389402717)) (node (lf 16577896633) (lf 8560181040999756775438) (lf 16577896633) (lf 16577896633))) (node (node (lf 999886538786652302) (lf 112160655638556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 882790749182656534) (lf 7315693605) (lf 7315693605)) (node (lf 141304358772929) (lf 8781442895090918227990) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 9003074047650059616292) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 6420241643651337650206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 936856485035114564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 3375485) (lf 8707755016679445807160) (lf 783713206178758790)) (node (lf 103916265447573) (lf 138550008840236) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839052823) (lf 131955086458956) (lf 5839052823) (lf 5839052823)) (node (lf 9445818464106941382832) (lf 9076536751577721241612) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100615985504407) (lf 7084369463003828371480) (lf 9076870068527682142312) (lf 100615985504407)) (node (lf 1548443) (lf 138552693194836) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1130493675953225742) (lf 16980353181) (lf 16980353181)) (node (lf 1040507) (lf 9002749779680795328532) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 8264916049926136627228) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9297978763947629002798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 882795697320525860) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 8560226081394077073430) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253509) (lf 3457357) (lf 9445669805729839185958) (lf 1253509)) (node (lf 7010555477762724118670) (lf 7084360459103108497438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 131953610063926) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374702) (lf 1062958374113345606) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 6420169582758764707864) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 65424633258023) (lf 1474612) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839069209) (lf 123159664394326) (lf 5839069209) (lf 5839069209)) (node (lf 13724936101521842143284) (lf 9445624755439914237964) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1253401) (lf 8265060162915189489688) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 9371729710346070769708) (lf 4362575901) (lf 4362575901)) (node (lf 8657838161) (lf 1071941932995690510) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345000124) (lf 8707745989688981749780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324114369164197927) (lf 7084369465202851627036) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1026937276964864197) (lf 117659421818926) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781959) (lf 1153059504323035172) (lf 16577781959) (lf 16577781959)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8781478931584518651940) (lf 1106053)) (node (lf 1417261) (lf 8855355975473992138780) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 7822284277342989189172) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 882802294390292528) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 8560181059691454447664) (lf 9887797121270128132100)) (node (lf 16174686383) (lf 7822338308443889827870) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 117660629778496) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 1130534363923857512) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 86321931657349) (lf 95667712540696) (lf 8560226107782356140102) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 17114783987) (lf 9445471634152094990350) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269899) (lf 7822131141761518780444) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130533258775068692) (lf 1990885) (lf 1990885)) (node (lf 70927023743041) (lf 7674584207470803320854) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1351813) (lf 3473717) (lf 9076689887159191650340) (lf 1351813)) (node (lf 103915728511141) (lf 95668115193886) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 131953475846196) (lf 15638077641) (lf 15638077641)) (node (lf 132507057873101) (lf 1130511270958104632) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3482023) (lf 9076861030542101807152) (lf 1171471)) (node (lf 31339638579237) (lf 9372026940224896368670) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 9372081002112122585152) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 6051171644292049518604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30238650343447) (lf 94568200896536) (lf 9445831952908610863174) (lf 30238650343447)) (node (lf 12953526453) (lf 131955086458956) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 1130533258238197772) (lf 6241820701) (lf 6241820701)) (node (lf 17248985321) (lf 9076861011850404134926) (lf 17248985321) (lf 17248985321))) (node (node (lf 2080612377) (lf 123155772080156) (lf 2080612377) (lf 2080612377)) (node (lf 17114325167) (lf 8855392013067104190508) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1130517865746268182) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686305) (lf 8560117995003019984918) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1237127) (lf 3178821) (lf 9445804912619148918820) (lf 1237127)) (node (lf 61026184060967) (lf 94568603549726) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 9298023804341949300790) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1062957274601717828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1450127) (lf 3473789) (lf 8781587028970692018232) (lf 1450127)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8855392030659290234956) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 7674638245168773726220) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 8855256894083166552088) (lf 9076897092324469669996) (lf 118209782161559)) (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1130500273023090702) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 9002758786880050085908) (lf 2056427) (lf 2056427))) (node (node (lf 1315106070263537668) (lf 6715398554930970476572) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 936838887815544859) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109961364422788) (lf 3244369) (lf 7231952435987167510576) (lf 109961364422788)) (node (lf 8781505959783715618958) (lf 9371756724247253647390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755400) (lf 8265105215404137693238) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 1130537660177088582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 7379400274593406222360) (lf 9445624786226239815748) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 131956428636256) (lf 6510157849) (lf 6510157849)) (node (lf 16980549861) (lf 9076861010750892507148) (lf 16980549861) (lf 16980549861))) (node (node (lf 204823) (lf 123155503644696) (lf 204823) (lf 204823)) (node (lf 8389107765) (lf 98967589650476) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 1130485979774369812) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023792239) (lf 8707754996888236507156) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 100617059360903) (lf 9297978754052024352796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839556) (lf 139649654702126) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13282160193960349040712) (lf 882796796832153638) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 9445480653445977653284) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7674728330355460833316) (lf 1204359)) (node (lf 59926672416781) (lf 117658213859356) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028807) (lf 109963242962996) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 936845489918836784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 3309929) (lf 9076689893756261417008) (lf 95118293049483)) (node (lf 16174817457) (lf 9371864810638310735902) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991998988336) (lf 1071986464089030764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235077) (lf 109961363914776) (lf 9076734941847163109446) (lf 117108257235077)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1130500272888872972) (lf 1728715) (lf 1728715)) (node (lf 17114783959) (lf 8560081961807954444302) (lf 17114783959) (lf 17114783959))) (node (node (lf 846763051944411276) (lf 9297870667660967264284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 8855337969871575646252) (lf 8523341879) (lf 8523341879)) (node (lf 133056612319460) (lf 1130538756333289492) (lf 133056612319460) (lf 133056612319460)) (node (lf 70926889394241) (lf 9002749780780306956310) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 130304812916909) (lf 109961766567966) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 9371900851529957670964) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 1130533261190987832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1215997189164187654) (lf 3162487) (lf 7305793459875714990136) (lf 1215997189164187654)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 117661166649416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057660081) (lf 6125057699778824273932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84022336846697872777953286) (lf 95667712540696) (lf 9076861048134287851600) (lf 84022336846697872777953286)) (node (lf 499763) (lf 1753174) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1130537656284774412) (lf 15101305037) (lf 15101305037)) (node (lf 140753999134952) (lf 6125057704176870785044) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 6509813785) (lf 6420241642551826022428) (lf 6509813785) (lf 6509813785)) (node (lf 4362543153) (lf 9298239971626505338924) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 1130537656955863062) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 7305793441184017317910) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9445525690541763067942) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 8855211861385427648542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 8855337975369133785142) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 1130537660042870852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1712269) (lf 3383707) (lf 9445777902016500924472) (lf 1712269)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 8855401037858544992332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056519836713138) (lf 7305739392490930634764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 8265006119719660945432) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 138554572243056) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 114852675792889672658419772) (lf 7674674278363839266836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692565637) (lf 8855220867485170778140) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512800755716) (lf 109962840309806) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 9076861016248450646038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033287691) (lf 3178841) (lf 8707691961886615994416) (lf 5033287691)) (node (lf 62125695688749) (lf 7822239229252087496734) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 9298239977124063477814) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202601) (lf 1130531063778312272) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46732801155093) (lf 8264843990133075312664) (lf 9002947964452679057476) (lf 46732801155093)) (node (lf 105015777091735) (lf 109963377180726) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054145536024) (lf 8855401042256591503444) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16443547829) (lf 6051207674188580175886) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 8265096191712208519192) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 792718756500865044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457101795695841518534718) (lf 9076734914359372414996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 126455515504774) (lf 105563585773596) (lf 126455515504774) (lf 126455515504774)) (node (lf 1468229558448218118) (lf 9371900848231422787630) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1621357445551800392) (lf 936839992360697894) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3391773) (lf 7674638258362913259556) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 9002893903664964468772) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 139648446742556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 9298059832039456702516) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930637) (lf 1062946279485440048) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 3244397) (lf 8781587024572645507120) (lf 13758472325)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 9298113881832055013440) (lf 7852433477) (lf 7852433477)) (node (lf 132507192107217) (lf 1130538762238869612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136348821) (lf 117657945423896) (lf 9076843028238220197958) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 123158724870216) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1663131) (lf 1130511268005314572) (lf 1663131) (lf 1663131)) (node (lf 16577650871) (lf 7231952417295469838350) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 98966515908636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 8855355984270085161004) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 1130494776001740822) (lf 7047258181) (lf 7047258181)) (node (lf 17249067249) (lf 6789194535126662774806) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8707908128071660404772) (lf 1105927)) (node (lf 6936768500368374268044) (lf 117658348077086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 9372026952319524274228) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1153022670079524920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 3342711) (lf 8781532985775163473976) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 1409068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 7305649320498383061004) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 87421443301523) (lf 7084360455804573614104) (lf 9445831958406169002064) (lf 87421443301523)) (node (lf 94905178124558540946620442) (lf 2080894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1153059502712422412) (lf 16980353237) (lf 16980353237)) (node (lf 140753999036600) (lf 7305649324896429572116) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 6510092317) (lf 7527046286976412385308) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 7084369475098456277038) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 1130494776941264932) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 8781532967083465801750) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 9445615762534310641702) (lf 13356032135)) (node (lf 131403519221927) (lf 7822203200455068467230) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 9298077847537477845046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 936857584546742342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3539327) (lf 9445795916415010439224) (lf 1204243)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 9372081008709192351820) (lf 5839167561) (lf 5839167561)) (node (lf 68727329169461) (lf 7674728317161321299980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7895918115861830975622) (lf 7822320290746845429784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 7379481350381815316524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 9445561709443177447444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125356406513796) (lf 98966515908636) (lf 125356406513796) (lf 125356406513796)) (node (lf 112713432342661) (lf 8855355985369596788782) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1071946881670430756) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11476787339) (lf 3293529) (lf 7674728336952530599984) (lf 11476787339)) (node (lf 1369155862660497452) (lf 105563719991326) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206733) (lf 7822320312737077985344) (lf 15101206733) (lf 15101206733)) (node (lf 62129856716849) (lf 1130537660848177232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 6346391613663047041048) (lf 9445777908613570691140) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 9372026969911710318676) (lf 778267) (lf 778267)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 8855401009271242670104) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 8855256905078282829868) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1130511268542185492) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 9445804903823055896596) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485291) (lf 8855301932278463594524) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 9298239972726016966702) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 1062940781927301158) (lf 15638257865) (lf 15638257865)) (node (lf 3211553) (lf 9002803831672416895012) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p33096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4afe1d892bd8ac206a295dc2eb25731cac81d52b7a4224a1a11ac5cd05be4a1c91492ac844f08d4113835ea56b466c42e52b3859a049a958c887102d4abe2888458a55b166c2fa52ab8b2a19aa954c5f5254f487c44752a585fe40ea951c24f03d148962d4849f07b11366210922489af135c28784d8a543017c8de529f891e1352367c6cf0b7a165a94ec4a107b14a0694a928102754a6e1759286a5330fe409c9281a502218294bc4c712c14a562e984cb07f14a4e027806e861b179c029840686170c2c1a5830ca5231994335879f0efd4a3e409928d91721f9a945c013001e0572944c00f02bd4a1e2e6804703d54a16070816905be07ac09d9283902a4a0645287f285b7016420242d785b60d0c16b527f8a6a49f62ab8572a333017c8cc527b8292157c26a4c158226150425b4b6996a630541b98b6896a70da41b1836516ed05960b287970f222d6a0b2cb530f162d520b0c165002e05828f5c71923d549e601a81d8a4ef038c09052638906498a93ac5350ae5193e00c809922d1192e327858d0c9549ce467881f915e207a938c5cb0be949be44788c310b648e2936c723207949ae39184b6a4d308645b852678956148217cc3470682156c0d542f585f20bd41af526587520eb40fd52638f6a15e2930c0e302bd497e2dc84570c9d49763a586669eaf05e40ba8f56a4b716e446a50618b9617348305259804208640e6525781c6049a92ac11f05a9494e36a82aaa13f427484f866f213545e60c591790a41492e085924aa4a31ee42bc457b8a6a14dc1f745798af614142bc524f91be493619f884d10810bbe17788c191b620ce4608832a49715048aa419d83120672924c55b0ae5491e24886d6a48b2174921c8c511611de63bc8660a483081400d523f85c207aa91ec3a1078548ee1258664a473175c1fb523780960fe291ac8091167229445952338076048a918c5e50b2d48be4498829917220a2916c5f3245707a4914c669111d21c64438870904b230c4125227a43e21aa466ce3b056e365243ac8cd118221d2912c03107d91b4e2cb874d0da61482911c391077d48861b48756a43f230c42d521d8a1a147c22d521b85c22bda3abc7450ead1d563a287548da31d3436852198b3e106c1eb5217832623ca368c6d10a41485615b85a1004a073a909c59f083a17d2908c31d241f203c4618834a41b038c091520b8ac20ec43c0516587524592904c53d07ba116a903c3a50e961c3c3d1877ea40b0dcc312875a8353062c0d447698e960e942ac87a70efe17841be85390ed213ee305812a889b15649024449889213ec226515b8a62187c8ad52058e961e9c901c3a50f0148062a1876882571d243b387690d9e16dc2cb4125824a004c09551ff80160014221808ca3fb00bc2df83cd8596077a1e5c3cd06820f2a8fdc03b07d147e62f38404a3ef01748fb517d850a45f28e2c001238947de26791aea3eb19ec2e385f6a3e716840e651f1807e07da8f7c5eb03ed47b617d81f8a3d70eac3be44ad895212b429051e98bbe07e245bc5df03ed1f1e2e386770bed1f0641a88390f821f1c45b889523cf1c2c2c085f4a39300048e451e5854e0d7a8f1c6f90e7947862ee8406a3bf00ec09351dd900a20da8edc8c3111d474e3e3887d09e90026004800123a60c728e0c1892381476607181628f071d2c3c151d7914a20e28eac48f0a41474e07f87ed106d462624d84f488ab16e422a83ee916b002400091888fdb23143f648a39186228a3e5c7cb1169359e6b48d670a4147464028890a39f170401e83eaa39b221c42b518981fe462427a4805918a2012211c423101b177420247cf8f9e20328e5c01b010b063c04251c98b3e17d48e3d18507b1471627a918b07b1470e452887ca38314841a4819ea37f182c33051bd8bd610128ddc5e903f146e6071815ca36f19bc849447988f215ca8dac435010946ce08e810b0035045e08381170035066e2a0819aa36314f425a5193a326238a8d7c5e7081146b62f58408a35706248c951a98bd607ea8d3c37b0791469642987dd91721f728d1c37d079146460c49190a34322943f7489f9172227a8cfc53708b546268c487eca33b1d243b4519b918a21428ccc5eb03f1465e1eb9195913e22e4429481d919620728c1c1892305464e2a2919186f606728c7c857110e202a8c6c4f5231721448c4c8c510f102ae2a280aaa307151c8c1477d8e961df28c3c0010b3e0f5c2fa918590a223144485183871206728c0c7d111ab182c32348a991521a5a416c82d11822332464c20304d122b62c985950cc11f462c5858d0cc11a6646486210fa222ac34c48a991aa235c45447d38fa622b28b9c37122e545fe8ab88c6a2fb0de41e147fb865a1fea19bc33705dd45ee10182448c871d241c386430ed5459e3a291668fef232c3fb517981d606a2415c8cb105545de2f1805d080945d6310821ea2e714cc310875aa2e30a7c8b7c20306fe0d7a8b6d159108d45ae1c0811122a945a60ce81990702049a8b3c5330eb145960c581470351458e2de83ec8cd3230c40746678cce1644334484b91be0efc3ebc7d71095222e3e0888b0b11208e4578822a2c3038c00d515f831606aa8aec48f096d456e34b875b1156456646588c8a2af235c46a47fb86ee0f0a055c18901560e140ce47d58faa1fea0cdc1890226066a8aac1890335) (ReplayFast.packedGroup 6 0xfe299bc68f0bed4cd68cc8fe4a6670bec8cc52c98b9a4b22998c07d0a414cbe2cf85c70cf617ca996c59d24e10bf62f482fc8ef305a433686850d1e19ec81a903d206e182c3bc532b8c1a1482994d18524e14c9e34285f2a64b03840b5813aa5df060497753218bba4c7e2058404a3d301742678406a067011c9424c6f8a7a12da25ec5dd113905a625e90330bba05a4609c40b113b014c20244bda066409425e803f009e01447c78fe50bae2274804872d0e6640ec81c84c705d6304a352c6a50c0d227681284bd00a23f942eb804d1e06013c7c7803f20660b7c44e85d90bb640dc81d825509964c7a44ec4bd00a23f940278f8f05be40942eb804d1e0600fc0b4840b2066103c263889d202e3fdc2d986070d4a40dc12a931e98271b3438588bb114a21841fd489d897a01447f2804f1f1e47a4812483d918a227225ed02502d2102c819883d0e6a1cb481e903b081e131480b803100de05fc1958f8f09ae15e42b584bd18dd20f68128169081640cc804840f202e16cc41e80cf1e06011460986070b8a177c2ec85db1fca40dc81d8255098a0b8498fc1ed25620fea609c6b9052e40f42bc856b0776324241ed03302d2103c80b840b006240247fb8c130bbe176c7f2903b00de012c170923f02ce20f2609cff702d2103c80b90330b66102c01883ed201237448da8fe50096175c609903b098a0b8491f8819101e210c46188bf106a1c2c36690390e5e12c481e8f41077205dc18f4c13a01240cc0b4840f202e16cc205803107d60fb47fb8dd1236a3f948f48f8f0a7a1ca439286e11fee402481e83b920723d0425b82d70576143c2b883cb0ad6304a8dac5b300620fb41f5853d03ee07e40378607236a4c7c990873b096e1ab428b849308be4c8e04a801aa6431cbc37585970cb618bc362531f8606060a98ec5a9094a1b9298dc1a102bd48461709211247d4c6604682550fb202dc3f2c8c30fc94c5e10b85a5088e4bd2412c82504fd47a602582df02e2258441ec80f118620d496842c791ae20f419f416982d2014c16344018bba1002163c169007e40cc81291e9009e01447c78fe50bae1cb4399903b2072131c96086cd05d60b1a98ac16f01654bce1d287a507914a56070816b0942009c07f528182660fe28f4d025007e40240278051009a3e3c7f28f0305be175c0b884c707f2218445287f3034604f2640c5af0c161a6c32445958b2a199260dc4cb05c64a024b0c2df259905a6819816912831774213840491631c7c18546e182f601ba0b4d033204a05a439a872d0e6640f481d90390ba6131436689411f1e05fc9658fe500964b0442e886310b6231444388c310a222c445e88770e0e2584037842d202e16a424f86e10f1213c24b0c01d0062489480b49418ba6012494a8863110e22f438582dd097b0bac8f44169a04a40240b489410bfe10b44b08fe502f2405c60d9009190240243948725207a40e424f8579077615ac27c895710f20f2c46280d510a23b040119224897312e428384bc92c340240bc92f290ff128401384f510f221fc462888710a222f41ec85810e1525068128169183640244b08fe500de00b47a0817712821c94640cc8120754be602592f892c340942ef81f900de0c0c018802d2076405c7a084c5094205dc4af8961091e12d428284d0983740240b3817b262a3f94640903b00da306a640c5d7009613141708c812581306e7a090090e521c9481e857920720b5c2b582bb18354c560b385df25e707e416e83032076174c26283f31903218c42d8887118622f443b870b25ce1b3498b4169a01240947c78049098e05a47f285d705be32020b4d2f3204a3e3c0b484c7201205c42ff81f9262a247a98bd0390e5e40f2979c06d02d12a2e07084a1027613d43fa8843110105a67c790091516059c0b48f4125df00b40374a8b9f1e40945458fe520124a5e16f85d70092131c640d2ef07f12a2e7c790250bbe07e45459315252d25067a0900920720b5c15d89409517177c0fc9025262a3e3c26385df03f207dc1d3900900ce060c54592f3017e3fdc00d83b701ca3204184872907952a2e7c78dd11e0606940d18a8aa62b1c7c26b51b58b660fac1f681070036082404a80bf23694a960ba8f40a53312fc26292a502c502ce02284c703460fe494c885f001622e43f380b2a6274ac41fc531187ee02dc946885ea61f15040cc530d8b1a1992985c5170a221342984c37b032d4c1e0f48281104b20944075305868a099a981c027094203841ec813b109e4c0646187f0a5ff15f497ec2df03d54bee22b83eea5db00dc97652df8b0215f4265929505c60b1e43192df0e150b0e16382c306bd4be696092b1247d1c3617082df0e1a40ea97bc8510942231443c84f8a5eb182431552f384ba22da978c2eb252a4bbe96692b1a562218a976c45707d54bae2e783f6a5d323144289224a5cf15ac27b425984b208a403f820ca5cb1984971c70f0b2d4b86969870a911b12fc2044589918a22342c452df910e22f23e5c7cb10ad4b7638f8408a47f175491f52db8c16192217ec2fd03f14b663058664a5af05f48ec52d58d36176433252d385ba07e2968c3b7063d1c362678f8e8e131c342c28708a59f068c78152cd8bae07aa965c5df23d947a68f48fe4a59309340f452c780e2006a962c863256207a2961c263206d4b062e984c507f1)) (q (ReplayFast.packedGroup 6 0x216c7c781690166059c6e8802d01c606ac2cc859d0b36167c81c9035202e12c409183ef08aa115c8b441ab90b63e3c071804f02d2409420b81ab0166059c8edc5cb24de476c938485b82d2409420b81ab016605c442d92f1269a4022940c5b925d9216e2e59271111e230c407885b250207aa8b8c3a722e14aee018806e83573f9405992bb1e8206ac9694707a57240ec02881690e0e40f439890390b3a1b342f7870b0cf60b741819036835701440b3802d1ba205bc0d58f8e8e0f01440b4868f0e0e17bc81b85810bca4b82969c0b325a305e480452cf855a049a95dc17501654ae602882fc90773e3c6e880cf1e0606940d188fc8f8f210c40c40b3907605a481285cb082e02cc0c0817b20123e3c26383f910c6221c40b87c7268a3f923e3c83b016640940bd8f8f098e05a420b85cb07f2216c461887709ee15ac81e8863110e225c0c0900925721f1c7fb52b980a205a481285cb082e20ec059817b1f1e131c1fc8861114a1fcc95c85e903f207dc16e825d259e04f295cc169204a105c41d80b302f63e3c26385cb07f2218445287f30302402481d82e3027a068c0678f02a5330fbc21847c782d2105c1db932d26b240e4391903a816702cc0b49025082e172c3e392991f1e131c1fc886310b6218444388c3114a205c44b88770fe613dc95c8ff7019e3c0c0d1856b027a4aec81e52b982d24cdc94d92b920794a663e38169204a105c41d802d0b96013c071929907f2218c42d88871186225c43b84f50936049c166932d207120e628384d08f8f02cc0b49025082e172c80487c71f1e131c98993448f8f40940b48417016620ec01685cb1ba2013c07188391fee49bc461888f242649c499692ad0bee405c2cc9039206a19b43e384b108aa45a4906526f901e216c93781ea907320ec071804f201240940b4841701664be481d802d0b9617b44bb903700de17842188839269149be1fc82dd097e058a059cfe500a2409441d802d1ba202cc17e903b098a06ac26b891e860717940fc41ab85f6038c96b91b903e6006c2af80bd075a06aa059c05102d2409420b883b0b9640241818f8f098e0fe443088a50fe649bc7fb80cf1e0602cc0d1824b027a0b740f9526f82d2172c20b84c707f2218c443889723ea484c9389037202e4b7c2f2934920750c0e028802d204a05a42f68dd101c60c0c4318887112e49bc7fb806f237610c439e80d50b7a12c490683ef0a8a45a2937c169082e172c9099271265a4ab48fa90170b3240e481a90370962182c8ef86ed24610c0e0288169082e172c1fc92c1097e40ec1818162a457037c00d4dd590be1f9e45c87e7016920e644788951186229442d883907f212fc0b182dd25a125de8fa824f245522f60c9808c907722f47f2883b1e8240946ea8f8f02fe25da6eac169082e172c26383f910b6218446188a510ee1fcc27a932509460bac6ea4977a04a20ec7a08dd124de40ec3958727207a40e425192d31fee03542bc8ec10ad6064c4bb930f11ed4b4e0b484170b964cdc44a88a510fa15ac27c526f82d2105c26292c110b6230c43b84f5094640e4936c73125ce40f260dc24f0cf648b245ec83b1e8205a481285cb00a20bf481d8417098a4b04431885b10c2221c46188a5112e22f443b87f309ea128c81c8c1b05ba0bec9928f8e9837014417e903b02d207e42f29037267e1c1e33b876f0bde1604383483ba04a306c7f281692012105c97c903b0b9620ec1fc886310b6221c461889710ee4cb427b926d207120ee41d81692012105c7a0926f20720b5c15d806d15c549be0b4841725f240ec93792fb25a605a42e5886107ed4bee0b484170b964ab481a8f412326405c0188dd10936137497d84551d8206640c989af0e4615e2937c169082e49ba969c8a510fa4d8a60dd02502d2402420b8f410b9601449b28f8f01c2131c60d83f9207621842f492d2a6cb40940288169082e172c8dd903b098a4b04431885b110e230c44b88bd10ee17d499685f7255a13dc97385810b3240e433690350aca40f4383870b0ebe1db416e87bd03f207cc1d0859122fa191a41dc169082e402441d8fe525f240ec9b28723207a15e42b58920a6cb40247a0903905ae0aec488536389f249b62b5926c907705a480484171e82172c028883b207617a49b18f8f098e0fe443092d3914a1fcc9699324a6c73d04804883b20764d8602891baa327009c909918526a520ee0b48417098a4b0442e886310b6231444388c30fb6225c41d887709ea126c25184a12072405c2de803107de10ec8c98ff701aa033c7608f03003e064c039808ca327126c6e883b725f60c8448a80f923254d7e028806ea6bb48fc9add2290be946ee18191baa6b3172c17184cb0f820c7a932d26503494d5e3bc85f2a6ab4c0444741f58bd207d2327c5450c9d4d4e2cf929ca6a30b748cc534b898a2c723e3c1690472115c9a586490ebe182c81e87c7206d4d3e17591e6a69b16746ead03b0e4e40e2004cdd51ba2126c00482bb095a40e29a5c23924bd499e02f91ac895f12bc933534982d217d4956859d206a40e4367860b206e1f1c9365347898e32da9a2c5cd25f909663078258a687172c1fb52fb806e05a42e59271255a166497d9034a3cf17340f588191086226445f91e6a6831f04968533f8e6240f299ed1f5112a229441c92d0a677178c2045339898e) (ReplayFast.packedGroup 6 0x2ec205804f237640ec0b485cb0f821fbe0bc831e8ef3002481280b3008a3c0c0678ff7076e032476084c11ba23d040c98173122a4c24471470d8012409405980451e0602ec03484c100963f94005804f12361c3417d900902e63d04174c0e305d11c360b080c503e51c1e2e592a907e5130e24784d0898301b405dc16900124094058c417163101ae09f801a80130024005806b26664b4203bc66d0cc101ae0b4806b0842405c2058fe50b9a00240b3919324263d04448888f118a230c428880f00ee40240588001004607a476080d51fee09340648f0280ef05e4004406b8012002c027817920124bbc952400980d6002c02791bd00d6002426190088013002c035804f02d23f942e684c100ee3f94035800b009e100c38681690176002c0bd8f4100d6013c2018143080a162c266803109b20fac00d8435001101de7f2806b0016013c201870d02d210142f190370b1612fc8fb903b0b9a48fc8f38819101e107442188c3202e220444c88bf106a13643858709063e126c2c086cd0eda1dbc1da84f30be240e481e85650cda01da261c00b02fe013c6e8816900de4bbc018802b1e82405c76084a1083a064c4af930f11dd13060378031005a405c7a0825b883a464a05dd017083a02ea03bc6f10f7901ae005806b1fca4ccc804825b02f6038c01685eb00ee05a421090170b3e102c02791f7081240ec25f85c90bea1f0444a831d114a0ab443e9189024d096e0358fe50bd605a421090170816002c0278f4109424b4c42888c510f22232035c1690b9a01dc21090170b3e102c00580bb23ee40ec035802d01c6096c0218f03098212fc8e2849b093e049c81c82ad059a40243e0831c8983002c071802d009e0ba693082e5817a006a12dc1690493167c12140b18016038c01681690b3e02c2035c1690b9a108480b840b00d5090e2e6935b03d501de16e93350816108480b8169001647dc81d80bb05c240242e682dd0b3e013c1218f41005a038c96b84bf0bea2254452887d09ea126c24f80768487102c210901702d217348c940bb82d21734005817b00d7464c7a0400b9f1e02ec804816d001601447c7806b009240942f5840504863e3c0358049204a102c00580411e0617ac1248ff70176402402892df258607da124c05104ba07da121cf8f00d601248129351001501ae05d800b00a202cc03585eb263d04f61218345049104e638f873c81773e3c0b781691f1e02ec0208f030016014402490250bd607dc12e8ff704c640dc33d92b9207613242e484050816108480b859f238a17bc24f88952072229443e926c81773e3c0b78f8f00164ae481d84c90166466416e80510bd607dc125813902d24a142058421202e2a2c7a0802d0b92167c12d8f0301763fdc0d1813d0fe61fd44528843112a22fc38340bb81aa3b040d180730175096e00580511f1e05a412e8263017e3fdc81b801b0cf6037c2f79355027504e600580b323320b7402885eb257240ec7c784c902d206047a0883b202e01d6210840480173e3c0b78f8f1fca002c02380b302d2173412d840b0842405c2cf807526b64a1a03acf8f1fca002c03a8f0302d2011c059825b0842405c2cf840b0b9a0bac81d81391fee09349ad81e882733e3c7f2800b008e02cc12d8421202e102c06a87270e563b0481c903d0046127c2b58137a44a462c27c407582d2011c059825b0842405c2cf840b00a617340678ff7183640dc03a85e3081240ec25f934e80eb011c059816904b6108480b859f0816173402992ed00ea3d0401680cf1fee179c3bc84090be612fc448888f118a230c42887f1101e07a41258137018e06849158138826f00b40b4859f003201e4760802301630f64912849b00ef4acc81c4075808e02cc12d8421202e102c0b485cd1ba6373c07084a125a6009c42b884f10a2215444388c3118a229440b87bf0fe221e43f7800d252a03ec9788f0300ee01d417281ed016204da172c36d05ca0ba419f8841109a221427a84f9098613042948502a5e3011c059825b0842405c0b4840b25a6215c4438817250e011c059825b0842405c0b4840b25a6215c44388970b3e1734175903b0bce033c9ab8ff6a5db01b412d52e180a6102296ec66f0bdd096e02380b300a605a412d92dd03023d049709283808e4c949419286a5cf10749a952dd808e02cc02992dd25c30bac8fc903aa5bb011c942c0b304b6014c0b492ef00de3d0401890171077167c20e930280173e3c7f280470166014c0b485cd201201ac16f840b250e204440c880f102a231442188c3114a1f6c44088350fe605c420e831f063a405c156803104b64a1409e813b1e82037c002800b037206c4279849b07d204a421d808d00360264760406b9f1e02cc0b4900902e201ac7f285cd05be4a1c40c88431102226490985f5202e166421084d9093613d412dc4bf09920c3481d406b8166014c2f5840510764b8405985eb00a607dc12e8f0304b6092c8cc82dd1f1e40240b8806b25ba40ec18484c9054a006c03881a3017704f43f988a50fd202ea96ec0b30bd6014c96e919890774b8405985eb00a607dc12d8f8f201205c441d52e182d240247fb80b30bd63e3c0b8919905ba4b8481d85c909924d02970c05325b94b7e99e8168911b223427a52d3804e4d4a937c053206b178c202485b8b924d6c94d41ab8c161912059c0b3254a))) (q (q (ReplayFast.packedGroup 6 0xdec8aa52d387460692968c4c51f314b361fc92cb90c2470c27b44ab89562c62964d0051e76096c80552c3854203b28c4c4a1238912ae00484ab11f140f681e805323c24622936cbe7026a2f02255c4ab005600248e5926d118a16cc1f683eb020e018499152b58bca07e400d82a501d949b68e584ab0056160c00488c50b660fb41f5818300c214f4462802b012a006c2498733096d49666ea83f6895712ac2c1800911f24b0c7578eff1dee49647808049098e4ad4782800911f249b295ac0230b9645d495a83f8a58b12d428b845aa587002425588f90b064b0c2b481a3197332e49158a88a587002475a8f8b0ad2110c65c8cb1256714dc22d92b18a2215ca952c05112ed4a5626384c9205d4a3e2219287804645d423892859002214a65bc2df15ed22667c88f891f163e647c2859f0086226247cc8f900a6478465b526d8b063bdc20093471e0149962b484f6a4b33bdc029830d11863c3477c82eb09923154195830aa48f1f9405a4563834e143c2b1523987d60fa42de84b68bf3223c2fbc5f90afa17da915c55b034d48a675f81931e7d12ae2558b18a40712c48b151cb80a6100a81ec4131e0112ae03084aa8ac706940d3834b069a144407691ca89570374018920323c216cc1f683eb0a7a10ec2c18009207a4bbc08384ab096248a42b181a5034e0d3428891ca8ac7158c2ed86070d62117c21a801aa45315e42b986b90a22181c22f87ab0b22191c00d82290109482e20990068ac71cec35c801b031e10d4042835b0412081429082990f46158a902c4131f19480e004920300a62312901c00908062312900c4350109372e6e58dcd0a4147de0d18f90a2e70b7c1708f988f931f2440b495d8afa0fda2c1d1f7009e160c009816302be0ea44ae800922be156c4d2495d809e25748f08583006223e4004495da3ee013c2c1801302c6057c1d48009006200ac8b9802d12ba457c282855b033232e40de8a02a3ef019c2c15173809e45ca8f6ceb708863f828f4d1852369479e91491b4a38f40142218ebaa2e7100c8b990270836405265bc41f083240622c1c04f0012160c20191c700de05fc8038569082632e465b8579098a1ca480851c7809e100c2c1800900de05fc0bd88c51dfa402c8038f3b0ad201142e583f710ba217c8cd8801109a11d423890050d0610ec8ad900ca38b46d42cf8027238d46f68c98818a377010c964487190e2225a8dac59f0be546a62e5869107ee464e9138474a313107c78250418d2219fc820517d90324ac44285175888648628b9c415081a40628b4d2c51031459e2ce85f8a2b716e41f546a18bb21a8430387a10fa1160e027840300de05ec2c18b18934b15a465c4627963e374c4d245838622002446288f90b660fac21d903d01ba4a0404a82810bbe006c0c691b4850323e446284130b663fd47f18f0120520edc12680430d164c1c14085830afa17142e885d5104e181c815902f107a1a84392862720621d4c816503d918a23e42d980d50d4a40e445b85df20770a3c303503988263f8c7808f3f1d7e40ac02180730326007c98c50378f6e0f2a812c0910035405e4ae8c7d038232e2804c7bb07953fde071926102c63f961d48f8f8ab6457a7a0c7b907953c0e2ec91be9d831e842bc4dd38a7606626e8c0b7251e07a26e7c4c52001306e28784b69517011440c85d7049a4b124bbc25f12c317940fb48f98832104c80a48f79e6e064c75b48ef85ba0582006d1a10019235e4ab890b036223da465c8f9037e2562462c41f0826409a461c5eb080d02ee02580ba917f05ac54548bb8e8a456a45cc18922d122be2cd9326914b17344bb48998b9a4d72446c18b24c922261b991748d4b176435248878cea4c5a442c04725fd220e025896090df1d1490247698ed211323aec7450eb906560c281948ee31d1c3b847778e8e1dda3b9c7470ee521a63a291728eb31d143ac475b8e8a1d6a3bac7470ee9213620e92d28ffb21343fe4843911221a23e6c8430f991f8e42187e28f93221c3e44863910e218a3f5c8870fd51f8644387e090cf22bc433433f91960cfa281c8d70a0520c646b8830907f229445d4801917221ba3edc8b910011f1646287da8f7f230c3df45039106140a19fc83f067d00363e2800c8f871f0c00647bf8f7e00323e4c7c900191f363e6800c91030624987487d808a4baa42bc53b2491214602592cc90831d34923483b8b4e496240cc04b2471203e3a492008feb0e848be47f38e96480a3f8c05b23d903b60c680ec8daf1d3436b477b8e961dea3bfc74b0efd1e063a58780832f06240cb4199831206620cfc189033d185e3a786168ecf1d243b347658e921d923b1c7490ec5069e0c581a6835b062c0d641a5831606923b5c7490ed51f061ba91668ef3179c8f4470d80b64b2a321c74b2415130602f91a882d3150c32140bb882e4b3412188190b32210c1f68881093613e2059c04500963be2005c45307d500262608009204a02cc0258fe5008a3c0c005804f0176402417d81f3018a46e47a081750012409405980451e06032476084c10016012c7f280bb20120bec02781f3018a46e47a0819302ba03ac38691bb1ba2238c2688505033102ee2608009204a02cc0258fe5008a3c0c005804f0ef2038c05d82dd03e603140ae40bb8016002481280b3008a3c0c0678ff7076e012c7f2870d097e) (ReplayFast.packedGroup 6 0x1b4205804f01aa3adc8f680730046331447b87e28f9b009c25084f910f221dc8cd921f12ba0f622c1c2390b060024140804308162064432885f251a200443091c30f9a2534216806301aa1f9c75a84c71d6315a40b784f68fcf206443091c310be20042b4847108861f9c0bc8175238e3ac496b8ff705fe3b1c2628ce68fcf1f9c761cff712dd2536205894c9d7b009c03984431179253640c88612386059c4a6817b1d7a131c9324ebd8ad213e427b849f25a21c947cb4eb59d6a15a42218470929b15a427c84f7093e12842628f470e4a3d223f3c56908e213e422184a11d611f36216840b0ad21f9c03180d51d7a01cc05a81a103463e2c930815f1e7a037c3e647e782ce13e427b84c7098a3e2c810817b1e7a128c392901e8b07010c1408239085a109c2058009202a01a4036806301aa15a475f80730046110c2c18cc51f1a05bc76187e7244a2534399902c9d87008c427885310aa1efc3ee91c309f2037c8ff849b0322048a4a6d0071f1a40bc185894c998b49847fb80e302c60ea48af85050a22116c66247e7a44a1c9481645839d7e008c79f9229094202348d283d484731f9c140843104723be47828f010b0602cc140840b001215a47618ef702de131c9665043a3862182761c04f001200c4140840b1d853cce9608f07898a4b2a761c56907ee217c430921f1002470c4478471117e10ec78385b907de126c27c84f102f205d42628efd1de63b0c786423985021f9c218840b001208e47f38fe3008a172c1fb885f10c2487c40091c3111e22fc7f485b9006215a4238843b07de126c27c84f102f205bc0ba84c51fbe3e1479b8fed009e3b0e17f92d684730a043f384310816002402182391e66409c40c885f10c221949468801238615a48218ec3240a3e42761c04f01aa3b0c03980b50342057c93080df1e861f3600f87cc9e9714e43b14f3380120a0420593191e6600c47a590471032217c4308801238611d4238868d0d0610ec8d7920582de131c27b51af9f363e4c2dc83ef09364bc4278504780124bb47c64f4b8ad20022799c0430062013c06a8f331032217c430928d1002470c2b4847508e21a34341843b1e96038c93081a1258e02d27a5cf4509f213c40ba84c51e961cac7a44f4589360fbc2dc85bd1e8a128c8234f339e66038c93092d70752457c00d83270a0a14440429277207f0d140ce4f339d7e01cc2b4804324523cfc0ba801f0fc63ccc21d844510ee40a427c85b909360fba11cc7e7050210c420580090472402c813881910be218440091c3006215a40bc847109f210ec24d83ef0b72035481f84451d85410e0b380310ad211c427b84f90876131c24d8f9107de05ec2de8f430946410a11cc2810fce10c498c8238917f166c34185ee84730024140840b0ad2010c018931f1132401c40c885f10c24a3440091c308ea11c433686790d0610ec807900d0b72182c32483ef0472126c75d84f900e605bc05a8f890342013c930489982f2246a3f3c2810816002421087e71fce03542b48fe11d6e47b494347e785021084029840b00121f9c7828eff0b9a167c06a8eaf22ea466c44885ef0cf24cec78442f385e6058a439c0472689216e2b4817510b51f8e238808d0fc621ca42dd2f710991f9e14084210816002442d88bf01aa1f9c44c91af20733e448fb9038a35f010c02985cd24262244447919b0cd245d40f4825526763b1244cd2ed1f151a962b486a48fcf014c06a80430fce226476180730046110c799884f10d60f5423884dd09d6247a799c7e50f7e02d406f931a913317342cf921304b6090c44882dd23364b5c44c47e780a603543f3856901c63af479e8175032624846e988e28fcf1f9c0af48bf85021084029817f0302010c20591af1e6640648228f91240a3d0c17588be9e671734993859f04b6090c79982eb1e914c9e7c590211e7a4c9617584c92505216e140840b08424c6442d4913a01623147c8485b80a646bc42d4899a2ea3ac242dd32511320c2c48990052022402c2cf885a922745cc0b88912a64b014c98f93239fee2ce448d84e5166d4c7e79d891aa63301b41404567808217342fc8ff30b3e484c42d8243112a40048e187271ffe127c39590030ace13e409984f0a3cf46ec34891e6a62f17e498b8ff28bf346ec34885f8a62f1734021859f2426096c121888f05ba19a48dd8f8725ae3ce2989c5c5081125360b882e309922532987c84f243e20622fcc6690bf14aa62e583f70b3e4aa2984c3b10ac2457a983c59f0be94b2680585cd2591476616e91d8902714dc22c47e782c6068416e90191fc23af402185cd03d601cc3f38812a607466c448921290e311d443885f69e7705d40bc8f3aa5ff16742fa5175804645d297dc5a907b10a061408b18a5e31cac96852058992411251bc917163a04c451b503d806223e62d983ea918b05b448d45838b9a175c81344ab849a3742140c4ab0012160c140903c8b0723e4018935e850312ac14080090b06472c4629205001215a40b787350e5a15e494a897ca5db068c81c520b875a069281cc56902de1a964b7922b12090a0600488f90062160c25591cb118a16cc1f5843b24161a9406e928105011a96004920b240a068c0b68031118a16cc1f683eb0a7a10ec06a86a500de40e400b9203120a06941a58341033a0b4c09052eb834a0ea41d681f2a5bf)) (q (ReplayFast.packedGroup 6 0x1956076801a8acf22442f744b18346132c54d447189620fba05cc0030ace0fc414080b9079e10c4238870d2572014400485df03ee092c022840b0ad219547cc92d1258221848e184f1093e1ccc7cb447180060144140856707e2002405c83cf0862177c0fb824b081615a432a847126c23e240bc806d0fca25ba238c4710f9a3e6232ac4c70fd219523e6c0450ba63ccc98a81791f1111c60228471202205e43e68f4902f63b0a238c045098a3ccc0b38f3b1fee339a05cc009050211c42b480030ace0114028840b01724ae443585df085a1c340fb90211f16092c2e9931490d74114799816f02ea3e447a182fb25ad02e614080030ace0024238804500a2102c2b4886b0bbe10b40fb9005049605e4799902126c223dc7c580b9098e1fa63f491c31d6121ae0048569008a402c0bc886b1e6641149b08f9123ee22342638a9a90d717142f483f71e0e4112238c567008a00241f880030502102c2f685cb08620fdc42f8861243e20048e1888f10d60024140840b0b9622fc662800325720fc414085ed0862014420580090d2219e423885e512ee07e46e782fb1d623e1a238c03100060144140840b001241342b484c508e23ac467384f108763e540368ff71e8921ae01880450b960fdc42f880110d61a44662486b8b9601141fb885f100221ac485c679198921b62c8864490d701141fb88612386217c946805110d607dc12580b9016e06840388073003621b44ae8977262a3e1a436c05110d607e49b0814124c23cec4368dcf24c921b6028897701aa3b12435c5e50bd2403c82681790ad2131427b457f80f608322b3c0030ace1a34813931910d615fc803486b8bbe014438692b910d515fe98c800300a2159c00485690d1a409c2ef81f7049605e42bf8f8d111a068c484890b252a1f9639485788aff159c140868d02f24c64001902700a210b44894567a6320a0400180090ace1a44346856900a2102c3f292b9205e17242bf486b9f1a22340d1816f252a24222bfc0090ad211d4823886b10020bec451889303f207cc2f785e5049615fc32b902a8fcb401c0bc892324c6248232ac04112cd159e00180510ace0a040018051263219549339027085a411c386891302f2401a32ac00300a225dc140840b001215a4346902b208e171c33c936108ea40bc43588011146224c2f788bf0afe40a432b865504961dbc0f9903105f61ad4803817912e1193e8ba84430c9d1a4e8c285ee8d1b499c0014567a35a3fd211cc3a30791000e00482810816000c77c82391df6159c780868d0ad246f2346c6910d263c1478787350e523bf497c8f0c8acf3bec205842700a610847828eff0b9a1a448da8891111e466c334884d1de610242f385e31e1a3c2494d824f1dee079c0bd91d88007159c0228009263208e4140840b0d1a3f747578fe7085a3f842b48eb508ea21b4435919b0fca487c1fa92c11fda131c7c2804f008a3adc0d080b5000648943928fea9d6f058493082ff1e6e3cec3e64eb580121a4c7f787350e523f7c7f68179098a25b2757c045081633562e5869107ee217c477c80119891a3600482390ace4c64140840b0d1a10b454588ee998b15a423a495d83463e5247bc1a31f1523be40c88650f8e217c400928d1fe615a447b8475088219b47fd88ef0b063e1a477c5d7008a23bc12582551ffa176496c468d8502102c2b38a8b0d1923be47780b88d1b08e47fc82810816159c004881910c2470c42f880107e24c642b48899086223dc23a8ff1006210ec341868d1ff6400c2dc83ef093613c43958dce929b4a148ba493b8b4a01cc0118217011e46941eb456784720a0420580090ace3f747f18569084e014c2108fe71fc2167c34884751002224c98985ee922700242b48ec3202a00242b48f3f094225bc4b585f98a6a49d42bec50f0969159e14082392632159c21385f91fea093400485690afa3e340b781a312161cd42bc490b9216482c49d457d850208e498c8567084e17e47fa824d001215a40278427085a405420580690afa05d479f926101c64b5c1d4915f0a1e141439983270966049a2bec57d1d863cfa2bec0430af917e67fa80090ad2401c0bc8cc48acf17e498c82390502102c004894d00a6108448990390ace4c5a489c2390502102c98c804f0842244a2bec4a1004e13e443c887723361f9433483d9017215f4477c1a111de07b2489c12d00124c5c9918f4310b705d448d45f984724c64140840b00122534029842110b64c8c4ae85f9122525767f888c51f0d216e004840b12ba3cec964885b0ad233161db892124a2245242dcff910b63ce24b3c1a3017121c6348887092bb3fcc2fc9018929b3fd42fc90268fcf110490c464fa50a11ca2c1c4c702de25b211cc2810472109c2c18ef91e0202cc2eb864e89eb12840b584f48c9f0a042138f01081600243278ef7098e3ac482183f88c9f00241408569085a3bfc2138f010816013c3f380d51d5e008c221864f02f205d477e8ef325ae0bdc9308ff705fe457c78685050a22131422d8cd48c9f013c6a2894d09361284779802d1fee038c09189670c9e006a4a6c4f923160f5247bc819244e11c23f3c16702f63bcc01384a109f221e443b919b243e48949608f0b0e4a3c322c1c2810472109c2c18fe3008a002420587e71f0a131c1fa90431d611f9e1408583047210b47f080090ad2) (q (ReplayFast.packedGroup 6 0x70c882840b008241248fe82c9229e3df42d4802715f907260ba9216838710ac89b81c31e5e01142b48474838710b48a185cb016a42bc21591370d220104824802f0b8207740ef837f00c6102c0648eef048a490407dc5f701be15a4448888f11261fb490f8801017211dc7eb843b01c60fbc7be849b02ea064c00f80fa808302d485781c70386010406880c9226e3bbc09e8021042607248938413063610b48a185a10d2247cc2e583f5900a159a18dc04101a244dc0e180c9016a071c09e90af1dde084c0e4912708262aea0e4c04d016a108481a880d215e44dc8a5867f22861b0c20f8b968083070c05a90af1e5e01047eb804f07ea44dc06b842b1dde008410981c9224e1c348a18ce723e6200c4038669105246ec141906b076e0c6a386c42b1019072679783f5226e035c7778073016a42bc1098021038610ac0208fd7009e00c43869143207a10ec04787e110160724761806e8e1b16848f984170d4b2014448927087eb01047eb8f2f038615a402783f50086011483591270bd601d21fac475009e0fd48a1880d224e17e62098b1887eb02d4857841f10e10c6e99990dc80833cbc0e18041063644dc2b484750bf2450c352841307e91a962b481a3025a32e22fcc1c31e5e010418d91370ad211d40d1812d083e32e223ac0b5215e102c210842d224e46a48a1431b825a3cbc0e181c7016a42bc06b842b1dde04f4109816f034603847be831b030243741db8a2d25a62ae218dc8ff1256069c915855f1266138c49840e180e6084c010804101c2064c23a41c3a20a070c030897d220a0c6c7be84a1038601b401480b5215e32dc1098eef01ae44dc2fc89a48637070c0c0831a8bf344147be84a10bf22c6a0e2c50f0ae5070e0e18fd70d4a44dc0b781c48d4b070c7eb81c7016a42bc06b8eef027a084c0b7890c8637070c7eb9105005216b405a90af063644dc06880d71e5e3bbc02080730346084c0e6924710050c6e0e18fd721ba05c488280b5215e10640e2806d076e15a45828f41163d07160e18fd7016a07140648f2f03461a920e2c465220a071c8578eef027a117410984431259070e88280b5215e013c7628ec71dde032406b8f2f226e10642b4870d21ba0edc0bc8ef30ffe20dc0e281c30322068477b8f7d02f60c6a77bc0290b5a4a7415b88590f9e073a18dd27723720ab416e831a9de700a42d6919b100a4a741ec81cf1efa126c1568ec324ad1c360bf9105226e10640278ef320d64ccc386843100dd3bce05a90af08c62a2c8a19127084e01ba0e2c3b702f20712763c0b5215e3b1402780290b5a084c0e6880710161f748e6897d253a0f641eb8f7d0936110c0bd920d226e0644068808b00e63cba762c1c7016a42bc016802b00ce3df4777813d042605d44864ec382f605fc86e82b71ef93ade40691429d6b0adc90a91dd0641339e33d8ce69227102c2108427084a44148a18913226d3ac6263841307f132de2d681cd231e0f62503c5df0b6a242e0fc81f703be45c40ee487f8b82077a3edc37907861f0e1a6824488eb022c3ee87c2816b036c89b80b5081611d48358051083e10648a19105116e177c2d9903a816b11d483592a5229601440678f2f016a449c022887d10be4a3440080d51dde01cc06d9137016e092c45b87da8fc710bc35d86068fb7242c8a146278b82077205ac87f01b644dc2b480b51efa064c0678f2f226e11d4835801f00e6021c02887e30876110c882803108420fa4461888124fe281a23ac0cf1e5e11d406d913701aa3bbc05a8f7d02ea064c2b4801f0fb6449c65b86268fb701cc021881910ba217c8de87c5251a1f6c336808b016e0714107824b076a0a62757c02f046207726eac0b9098e373e8e9886092cf00bc0ec447588ea259a673d035229511d6205841f0826450c1fac4bd224d02d60678f2f005a0fd47eb817b19ce449c022804f01b6035489b8eef0ad2104c03980b520d64a948a5887d10be4a3440080b708ea092c33c88b7228502d60398413008a038c0bd804f0bae206442f8865251a1f1c05a81a102ba0b740f54ce7809e036c06a91371dde15a40378cb7a26e102c2108427220a4a3c8a143f587ea259e06d913687eb259c8a180cf1e5e068c06a8eef00e60fd4893894180a625021fac0410826131c6ea83f492cf033c79781a30082107c06a8eef00e6259c89385cb24b1259e232812d019e014c4b3906b254a17ac975914b03ee19e41478a9c92cf014c4b384211119259e0f1812d25de259c86e4afd89424c3c1ec497d883a450c20c840f226e108c8934977a34220224b7c31106160b7c57e4967861632da4b0c111070225762a291549227173406488f79dde0a0434880cf215d223689b91051e5e118c857859f0b9a17d4448919b22ea21fe06a8eee8d1b00a41ec81cf09364b3a231c5cd23cd117622e850908c5160e2eb804b049e45a2131c63f0d8507ee13185e503f515fe1318960850347a48ba40b980924ce2001c0b90d1a3c0498c80030b063bda001d31901721a347808003050200249b08f0d0ba601442058569098a15fc78285df085a1c340fc8eff1dfa0b740bc897d10fe3fdc779457fa6c23c3426285690ba601442bf85e503f20bec77e8179123d15fe784867923260fca116c22d0c1e15fa435c6910cf23ff23f4c5e903ed1f962f7870b107e22523e6c2a71081) (ReplayFast.packedGroup 6 0x40528ffc36f0dbe1d628fbc29325e545a61c280a1032e040c0878f910a12018400d924122d247b606780848f5f0e1c3d751e988fe14dc2b951dd813a47728f3c6530ee94776049801aa3b3144422f51d388b6471e2dc83eca37b0efc8b6875a918323043b951a18f6a46828d7c119096d1e6e2ac879b0ae918561b786150eb11ebe29c87aea35b14ec8aa5193870a464a8d4c47f0ae546962ac8572a08f124c07647af8f5e411a8d0c4890af1464e29d8f90a31f0ccc1e151698142065c8b48244a2e30e943d1837906660f1a8b4c23f021e45862dd81dea00f0de41429006a29f123c269514b8142460a8a1c7b7209144de2bc912789122cea882c53910cd4376958845ea15f046416a506b80ae006a826c6531151412619983caa08f18f48ce5045859200e40ef4f9981ba08fc0268f98a07718fc0528244a07301748dc48a991521dd21cfc39f06520f0a817c55b22c940b6939821a8eef1d1c382829d0eed40ae1cf8329078d3f861be900a905b0eb47f04615905a0afa041c2450106185421c502786a60902810c48f0965407e3dc9014a033047c8aa4a298c4a28a280ac32f07954046379876688930224224500f8de21d9a3bbd24f0eed402e145900787420f22802c3a104d93fde29d92de9fdf1c143b94fed8f723f7a7f5c50f09653f9e14e82c690cf155c2ba444987a214ac43384488a570dac29580891fc703e40ca4fe1818a3e3a7efc5350ae93f5e062826c9df31f4477c486790ce1fe27ccc02f00dd3e5e2f3889c9f2b10e42904f91814206727c6c23f040e19127c5c4b709663e2601d915a9f0b0ca41e54f7d807207627a4c3291e813d1e29d91909e8b14ec0ce4f4380ba100a79fc5ad0e193cf60bd92609e7716d479bc02f03b91006213840095fb2fa415c8afc9e6700a45f4918f24493cbe02a91609e1f175c0f442ab81ca0aaa0fdc05703f53c362ac877e9e17016481a4f09894a4bea2bfc0570afd3c1e2e685f49e0b17349094f01858e206c10f45958b26165277fc6a30c0d3bf601a81dc9df317643034eb78b823ada66ac03919a91a362d6868c9def157c8af4ef3807216fc16781de9ddf00dc1f444cd899a1022763c5a10e19184e2e0803d07dd0836309820c9d8b16842e3867b07ea1c32761c5c70be93ade01e83ec9d3f487c05c497792ee073a005c5b30852002a74ec03b2405002e01b800a99cf17449514cd58b6a0b240ef4be985722fa265cc05d10192fa62d581ce972f17743034afda3ba0c724bbc97701fd249649189250f0e249a503c1a3147523de03981930115223634983d6864f010c193470d8042084c0e646a5804e0adc0e744ab808e4bf2193c073095507262df81de81f70edc19040b58052104435281ce80833a7c74e8041209200bc07d80530e1a22348359199016a17ac0fb917103ba16fc39e80fb016a22348358327233102d6446906b016a42bc386914301f623dc21291370d2207240298041209200bc0ec81df041e162c0fb8a058496244e13f922f0bed223607d88f7084a108438691430392244c44649a58a0a135247bc0fb00a60104824802f11ee077c4bec58b080923de05a90af01f6014c386914319ce0104824802f03922c8420285eb0bc641ac8a586c3049e035c56788710b160772438c37f22f51c364a080fa839303ec029840b1d6e03ec0298041209200bc205806f016a107420f9105226e17041f680d703be077408c837f2396091424783532482070e0a180ec81f703ec893870d2286105c05a90af0192035c7979137008a335207dc1c9008241240178eef0386077c1bf80fa8387449c3869143082e172c0e18041209200bc2e085bf220a453c39e8023244a213c90f80b90ffe3f5a07dc1c9016a45ec1228eef224e1c348a184170b96070c0209049005e42bc0ea897d20d621c4797804d01a2490489b88f70d2203ec882497d869a0d4c02881f300de0c941848141248121c61268ace8e1b07240e191270082412401780b5215e3a7c74e85b503be0dfc23a906b0bae012c386840f0826441489b91cf01a2035c23f8f2f1dde45ec1268073016e2fa494684e310be0fea386c0412092072401785b503be0dfc0e180b5215e1c34797804d019201bc122834d0ff621c486e83b7160921c677781c906fe070c893804120920b240bf8f7d032e3f5c26b8193098e2812386ce9d1d3e0104824847520d6072401785b503be0dfc0e180b5215e0934386913701ae45ec56747ff809e05fc037470d9d3a3a7c020904908ea41ac2da81c3224e02d48578569237a19b433f86070bb2452a23ac02f00a2281a18dc5b503b907260e191270082412401781d903ba16d42df81c900de0cc439e41c9808241242da91430b961704882840f016a42bc028804f009a41ac7eb8f2f049a4c520e1d12700824124017840b00da070c882831b226e034406b842f1e5e3bbc8a1802300e6167c0e481dd0b7e453c99492248393172c8828eef00460104824802f041e07240ef85bf229e48944278853243e1f7405c808b1fae06440c992771ef9072677791050082412405a837f048a0d3423a91fd0592453c7be84b9032e12940e44475a15e43741e18179076e245218dd12703864414036806308160104824802f016a42bc74f8e9d08ca10c450385b520d6077c18d90dd15163cbc0648eef08ba05e422189188637))))) (q (q (q (ReplayFast.packedGroup 6 0x169c045834f04ce24b46838d491a2236f46af8ec71016473490e917526f5357e6af824d1bf536f66de824d1a89344630592d49a0f0d3c1ac826715a524b61a7835904ce341c2d340b38b4e0d641a7892d04ce02cc683cd111a0e371e1268ad281670d3c1ac892d04ce147c1a3936f047e36142d3850d2716487422d8dc708864dc4059821300d22e52059cdbd016635142eb8073049a4c429c5c18d031e10349c58dc79b8e354c6f78213049a2d8a496cd851d8a24b490e938d082a1034725538da6e201a458c521d831a063c9c5492d81160d1c1ac936f047e16bc4968c810d36487421686069d8b0d641a78ec4a71700c400d53898426371a6c2c18d031e36149c2c02f0035361669285a706b20d1c11f800904264dc40c4802d25ce36129bec66d04fe084c9b78008a6f30ae455a53778f8a023a990c67f08e54a2e11f864a9e7f35245694ec584d24df274bcb8d137606cc5254e3f876e0ef471f4e298cc21e649654e138bb21982701c03b24ed35de0c681890072048a3dfc60b2461169e6c887bf1c36022c58c841d0b4e35da6c8c18d031e35f6034801a9aef102c20e841f1c1e385c68ac5b9196932ee2e485f4996b11441f547bf831a063c3df801a8e1f1c3c9bb86d699671dbc65a492d86b20d3c0c7818b0bb2177c13480c68f7f00c43df808a8fc3103458c47d98b2219323dfce0f005a35dc68a850d0a36128425a87bf1c2e4874221841900d232ca3dfc5af0a2a146c357842f0c0e17742ed8e131c52134420784c5197503c61708ade81174dc404580f10b4f00c470741d18cde17c2078c08b1a2a387c9b880f1043200bc6e040f18a1a147c1e784610116345470f834706b20914701408ba6e20d1c1ac82450a3e14342d38d2d00621184727802f1ace24b40348e670116358c0688e79088610345ca408b9cce00bc6ed85ad005a363400e818900e601140c9808b00ce1f643f088e50f7e202c07881d0925b4dc44968069206934d60348f0a925b169c9b8802f1bb6359c0188e4f1a5a3a5c79f892d100e20a469a8e89083619ec73c938101a2358a69ac5a726e200bc6ed8d2d1d2e4c84496cec51d12109c58c48f78b8e46222d3d371068e0d641228d9100d21434018802d0a3e118469a82170b4e111c69e9385206a36022d3c51b0a1a00c401684b5042e00749458d7d0b4e4de45ca8b9b09da019c49645a78b4e085c38688070fba034447b8d52a70f01cc04753858a3e14341e7840f08c22e529bfd1d110754b9e0c989c09a7b06249bf4d35803a147c2868031005e00b42308d1d1ace343468492e71a5234d469e93791a123474286851b096a12845cd4d3d9a123474286851b085e1a8c2118d210e5e34f425a8689081e128465e4d359a12343468e83470a1a0d5428d8d3505b212ec9c252e7a3e6202c8e692e69277111c49d5385894a0af45b85383900a209a945c031005e371a729c2fb251536461a38359048a4dc49b78d911ace394c68685a7006219d4304801d039a201c44f88290c564de406893811a0d394e286851f26e200c4230834706b209149b78d910cea18246b38e530b4e20ec403889f1052221c3159379270203446a9538184a209fa729c0311c06371a6c8cd671a62147c0c4850d13364e046c8803b08c2380c7295381832634c29bfc193137d4dbe01793709c07111c5cc4d679ace4dbc6964d678426085c6ed4d499a9209441268e029a93147c28a850d0a3635241278d66a6fb063c0c580c6a6f737bc1268d52a6f34de422284411a394de669284471c8d4dde397877e87eb0fd48f95375a3e64dce40288910be14dc60c6818f00354dbe10a8d0c9b9f13146e792c0a6db047c08983348c6f197c202462f8c5e18dc2cb536b8b7216dc25953698f520e242a3934d233a1ba49ae40818a82020403c8521069206729b3d18300664c9a9b2c15302b2006a9b1c20904d94d7631a862d0b2d056e1d4855f02b606a29adc3a9028e06929acc55f0292069a9abc55f029206a29aac3a902ae069219cc5bd1d3a0fb4054819e8447145c28884d4843b088c19c821ca5b71a7c96d53538a821eac378934ca6a3162c2c8864d0d854d3e3068438a69b0e243b353498f0e22a292cc54724b14c9e2a39326a68f151c1c487a90ecd4d162a383890f52467299bc547266d09be38b855d0efd09ae137834d04d54d060898880a5e30e04978533f8f0a15e299ec44721814ce629d916aa66f044499353358146460a996c7ab0af14c9e1c49154a647028c0cc52df8a724b7a98fc33326371eb41e3531986661ee41e352a386664a8a98bc37d23394c5629d87a725f54c4e1bb832d078d4c3e13b81ff0c46022410f52fd873a15543ba52fb8ab215d297bc3a50f3a0f1a979c3a105160f0a978c111032d4bb623588a8a51b16ec0ee526587424a323fec3710a561b7c3fe88d324c94b7e3d9919ca5a714c43ad504d83fe3c0236ac27720990aae36a82aaa5a30b1c40d821aa59f0cbc1e352cd80b607ca0edc5bb03b54b2e38c877e85670acc0ca52c98a6a219a963c0ef032d4a8e1bd83c6a357028c8d5528f87420a341e4500b86fa1eb4805528d85161fea943c1ff04ee087a932c6250a621d7292cc3892339491e2ac87a10ae921be298886ea45f0e240cd52298e56135a90bc6df0c29482e3d59010a40b18e43188596a4070ccc7a050158f6e) (ReplayFast.packedGroup 6 0xfc31b8e0f1aa637bc6d3824d02de243a01fc5150a36134c1a7835904ce102c0328d41250200fc72f8d311b5a131c56b403f807e0194209841f1aae34846f98e6300e60d5468c8e6a9a83350472f84191c85350620784131c8d28de6b1937106b214541a7851b0316014c0318051009e018413384d3159e28dc6a04d679ac64dc26a0cda11b3a09346a0470f869e01441ac804d04ce1c3c6f44d63801e00ac0594d5b84a22faa698cd311c2d35362eb804b0cd248ec0f44d15805216b40e6470f9c4601346a6825515a50d562d7860b0d3617642cb86610a2a0d3c1aa851b0e1d10a62148d149a8b06fc0dc88e09a7b06cc47646a58b5a1a9269cc43b1a6b167c1eb4d319bee09346ad4b97806a2e5a696c039011534a601e808a8f971f2c98e4bd78d62177c2d34b978b7608f40ee4a478192033c059466585d6319228fc25524da29720c7c1af13a504a6017808a816b1ac42d78b96815b1784332408b84664a32032c08b015a39e42128e67085e3a2428f8e4f00ca376c2d6840b2652022c0568e79084a399c2178e890a3e393c0328ddb0b5a00a4205818d03120f6494e849b1b1a00b409482ad0169019601780ad1cf2022c032842f1d11019628f808b031a143428d818f148e12cc5eb8d7700ca006a5ebc0ad1cf2022c28f8e4f084a399c2e5859f081606340c78d8d004e4a74427921f017236cc027801a948f022c0568e79084a399c2e5851f1c9e3bcc12d8d8c8a3f022c056842b1cf1022e045851f009a358a4bbc5ab057a25da28fc08b0a3e013c6d9451f815e2f5c6ff851f1c9e022c00780ad1cf20d641a3834f0316035c06d8e1f04ce091412686270346359c5234d25849a068c5174bd780a2022a28fc51f16312bf616f8afc8a3f022c029840f1ccd022e0568e7901ae036c04540ad8a3e399c28a80ad0a3648740278db309a6131c59b4a0780c6006a28fc0ad1a4a34b401b805326e102b650384650a1a147c22c8d251a5a0d641a38189031e00ac06a82410159281e6928d2d031a063c01a801b1a52281c6ff8d251a5a01346b180d51c3e0d641a780af049a099c0318bd69a5334a402984131ccd281e694805700b6358c6d9818b140d34a60c7818d1a4a34b401a801a8503106c1404d2588ca147c286808708be34940298e671a52393c0298e6700c62c6481e84151d1134a6221840d00c632c2692c4650a3e1434043845f031a06240c7921d1c9e110c504801b005a064c6c643cd879a077c16484b69a3b064c4d44d1984aa17446e84d119a2227dc4c681b511e134466868a7f035e2542686c1bb03622412684c00f018d32d694283d6948328240d88a8c938b166c2f949af961e26bc0d88a40938714cc1ba875a929b017c8f74849903e2122496c2fd09a924a6763938304fd2096127882519cd24361758bc281ff0b7c565400d801a03fa47bc2170d0a09fa2d3c5af0c0d02ce04580b30c6e169a3f0c8f7083a1f8247bce43082e392a3f0c40f1cc518de2dc8031085632d22d3c6370b4e0d641a39371005e08fc3f0892900d2201e20e8b188fc306240c58a2d133606bc033890c8c6f18dc694818d031e1f8431b8d290b4e0d640c683470312063c00d802f047e375c109899a8fc3006c01681931b1118de05985a701160d641a785af0d5e10bc30385d90bbe09a40688f3e8c631eb41e440b38116147c28680b3243a116c31885e50c6e1f8473a88f703f11f860c6818f270a18dc69285a7016618c42f281f704964874723808b0c16147c286845b06b20d1c28d823f138600247639371157a201c016806910522aec9be83d10c922b042db84ba8c6f487449686370fc2105420d8e428fc3063c0c6801b0b4e24b4348921d0fc20d641a3802f047e193c4a646378b4e24b4059921d0c6217940fb857f0fc20d640c68347031e006c017802d047e18dc4a6917510a621643ee87cf1d8e351475e8d70929b00bc4948069157518de348840b083618dc4948ac4925b022c059851f0a1a487422d86310bca07e447b85a70fc20d640c68347031e392c221801b005e00b411f8dd71b12084c69e48f78bca182c28a834f11ed1f8605986310bca022c305851f0a1a487422d8515069e07e43f08d2911ef16bc34d8e290c891f862d380b3031a063c9c2921d1a3a106c348818d031e006c90e8d1d005a34243f082fd1a7217248c447e1805a3424686834706aa346416882b700d22b8a318c18d031e4e142d386310fc20d641a3823f157d1f869b789c3243a24a43f0841b1a52084c6eb47e1a43a24a40c6818f003600b43f08d291a62342434888f68fc3084c2218dd71bbe25349904631816648742d38359069e177c0fb826d125a18c41078f3b1a22364449487e113873494109800892534e2468e4631831a063c6be8359069e02cc2ef81f704da145404585af03f224b4286921d0b4e0d1c0c4851b0c0e1ab41e485771a6a18c4399832b09663e644948d811386271427088e49b03062c0dd81b111fd24a64948b8b09c22e22318c6ad0b5e38fc6c087130312062c2cb86311d2d36060c6834f06aa063c0c5830902be357e033801a9a6b145428d8d078e3e1342496c42705b502ce4968ec5125a169c9b7834706b208fc059818d031e341c6888d350035344628f85150a1a146c69082131b95341e0c49371005a34d46c092e71a4124b61ac936f1b0a)) (q (ReplayFast.packedGroup 6 0x189c0ed927908b924ce52a81af12654f2631180890439089e11382389ceb397c8bf8e74a5af45fc3ad5253853a4aaa185c14b03de0c2a7f1c54103393e46180835e95db2bfc5768313161d0c061808fe2844f36241bd8f91076215840d482ff25c64c2432181890e963f8c1af820d044e065c13792d68ddf190437787649fc703a4929452f86da14bc7f153c78b6e1bf2054c545021e02a2425c84b1b594f161b483131c524f0e8b69222a7831be485753bf83fe1dda177d2e110d104d609a82ee8eaf157c81d421186d6084415c82af0ead415e1be900e89ff095482b42bf86c60afa054c0a90331094e8ab874709fe094a9dec3690eb54eee388871b0c5d4ee624b80ed06ae1482369c5e70da54aae0ff836b067d08e61bd82388ebb0dbc3ae45938b264aaa9dbd32726ce049a9dac81d067e0ad410d53b38fa206aa9d8c38706bd4ebe2dd86449fcf0e547f346d78c7a07243b2449989321b5a9d6c4b5096e1bd41f553ab8dbe14b407b8614a7530dbc73a53a78db61622807c53f201d463e1d1918ea74b04cc1774d7d854a0c223e4c5dd0b2d1d8e378876284c3012c3e48e3e841b09841064777872a194c2a8877685df0e5c38282ef1b591d5e92688d30ead07de9ad814703ee35f29d1c23f274316ec9cd539f854a0d7a9cec5b503bd4e6e01781dea7331c7c0a788b19162253426b53978b6a04f290bc53301f2485a9cac48f24f51c5638a8606a637176c390487f807a21fa986c6f50b2d07261228241006a0722808c38320211b9e1c1930d078d1b8e1c1832f2635160637385810dc54e4e1b2821ea723003c091538f87023bf29c6d37d005e0b4277ec1111dfa4bc204cc209013248029c5c5b50b620b5a9c4c427219546c61ee91b0a70b16dc3235383a4e61d5a764d0771fe20864764537d85a24c840ee537ba4e608829b8c5bb0c8d4dbe2c8864682af055c0a8801aa69b4ca402d82669e1f1d34787532984da0c0c13351d58a7a4752986d30d1bd1083603f820ca07b1be481e411f8df2150408f4efda6423bf416852cb87564b2a990c2d10b7e0b5208fc11f22b93cfe298861f0eb93c6616985bb1e7d210e78c82191df520c601681228897210c2254253872a455c4188253058d4c7e3d1929ca63b1e8c98942578736194c12b41f783ee0c22988c5190a1612d2986c2cd264d4b9e44f8892847b08f40cf42c186fe0b049734f9187460f1a376c5e50cc51b063d8863d0d81125624a87110dda3e4297bc29f06094b9e115835ea5c706a402a915ea5c3231c8ab8daca5bf013c0ae41f78bd207da96ec8d91b594b560278162a5a701443f452bb84da099c2f281f980a207e2954c40b0be94a7638c8d88a50b127c86044c18aa2397a0fac1f5098207cc02d84d6a4db1bcc9a344ff89fe1dca3b8c63d0f5235da129c2530ee1495637c923b82320b5a735c37f1cd60b4290ec619043d47fe2ec8596a3df18fc09e480f869a091a080c63b101d03f6080800501f9476628291d883ef015c0fb406b828a01aa8f3c79f23d50cf609f904684a70cf412982eca2df0634150916e8def1bdc39e51afa0ce3f3416f90d0838f071c16847f9903e1fe223dc47b04c546568ca862aa2d3042408d801aa0d7189c25c503d8702495281dd3650351409e2c5930ca0330d4c1a282d29fdf041400d4f99835245e40b14f9185461b5a3e5c7cb1c3d3cfe16982d50072077279ec2a1003539e629e83dd1cf212ca787c2a306bd3c2600c81629d8b4b842184ebd80a207ca056cd89015a190a758c1d302793a5e160835e9d1315841d887829b7b15046de4dff870237fa73cc51708b139d630f92d28e27046425c465b8e26196a735c353048d197e1c091548cb7196c32f85968dab0e6c36a4e679b4245a2454c78f115134c62178d30938b17344e2408183120202231c41b08c5092620e82489cc7104495443398b7a0ce272fc39b23cd36361d18d8c9a93171c6a44a478b56291a727c37d263d392e14a903a9c8f01247584cb7805232da721c02725390bce07482f29b6715546d94dad872e36b26bbc3831aed38fe0258f0e9c5314b48ff4e2386fa4bda70fc0271e1113362f184cc9c2f013c79e4e0f870a3e426ffc54120311e6e29c879a9bf70e8c7c74df78cea173c12886090cad37ce1bd819a88e316f42384627807a189a6f7c37d25bd37a62a3934c9bbf10b481e48c380be230a6edc3a326ad375e2ad85749ba3473c940823e9b7b45540ce8079236536ce1ce87729b5b15447f74da78ab20eac3bf433987ce151419c4da181424bc26cec7a50fe53646051934085cf455c3ba877109fe0b9c163400d80e6007c0064d8d85220f22454c3930ca609e44544d898ac20ec43bf4d858a0a143c6c0c6f9235d35f60a383a9060935de37987649ae30df41d1931e9acf09a4136807920d5358e1bf902705a5355e2a2819c9aa71c54971423b8b7608ec0ee468da33620143464471807611c26a4c59b25b910ae21592ba9a8310b425e4d318bbe348624086069a33013c071817b02c5291e15e81ce946f198438b830c921f0b7c12147e188a21912387cb090a3726a41aac1b1147501962628b36807f00fc0268a46807f01941ac8189069e062c51b8d6700a601440308267007e0f3c3f083550e1e3524487899d035e28ba01fc34f06b2019451b8d6700a2099c030804f00a6) (ReplayFast.packedGroup 6 0x1c94394931310162bcc82790bd2106406c88183b9057205e4190504f881e431c814912521220ee494282b906421e1c2738b150e2e2c32579d107081e44a2405d31322a63f8c2d985b50b321cb439285db0e522bcca0c904f081e00a4865912f17d24a1424f880b0c3e248a827d0ef2182443484582b9042a072c401866902f20c8418e827905ba38fc0fc905e95e74c4c8a98fe30b6616bc2da872d0e4a1ca43438689239a3f6c83f8ff3210e1d4c15c900315e62022801cff31076035c7654fdb881e3fd482a90949fab42f47de8fa985be416a769c6710d1228dc8424d159a2a400c51b8675209d34560148d151076073c10a8ed301ae245a7c9cf9b1f523ec47ea92af1f253e6e7ed8fb5255e3e6a7d4c6891f524732829c6710d124734581905305be3ea67d48f8720ab1d4c9425053946e4152581caf50f1e2c0a255c6e50b0a12aa57ed1cd1ff642b47d29053005205c457e53138bb6180c44e52af80522fa2942c029093e0ae4a108be895e722cc2c084ed09be0c84942878f0e2e2bcc6bb8b5aa50b2bac6bb8b4ea46b48d40e751cda0de4a1420791cd20e14a1683d90770d0e41ca25ec603097947360298422a2a7180c58c506591b245644e1502183622aa2803c1b114853f8e3008b3a9fb34a148714f33881e3cca79fc05300dd3cce44e90ca96a34194207905e965b0dec7f14b1f8a2e142425949ad975e189466749258aae453a455c8ab22a1248e8e683da922f002489f82b921a10d8606d83ca826f127c09b421d8b6616bc30085b50c06163439687250bb61ca42f6941f043a0d8423f92ae8d2b005c9c843618bda1ca42ed87250e5a163430185b50c0216bc2d9941f043a0d8448b8b390d2a1fde2748b188d2b0ed43fb862116721a5455d8ac109c614f48108ac28d2b0294148813c86c317b439485db0e4a1cb42c686030b6a18042d785b3283e08745908b5109d2138c5a2941b1699087610e83610d2a2c845a28b5109de138c4918b4d1be6376c4d881b314851a5634a861f076a1fdc48bc79316711fde8a890df2096441c15c80291e66103c5f4912910121de48eb8fd902e20c8234ac361162e2cb459484ef09c624645958df31bb6269c0d98a3886c30d8436f8695284a2b9234ac7f70c3e1a5458f87931157127c883469587a2249427484df16aa1c5c5a5436186c21a543fbcb2109d22d4234ac61f22a2440c3c983d1163d0d8658b84e91659087648b941d16324c4c10e8ae5165e2ca436f83610c422af41bc900726322b441d28b330cc61e1c329915286c345443c384df16661c5c595421da6264944232941d240609cc2989427074a113498a8717078e19441b08379135a2d1457489ab1582187c044869511561fdc40e9159032a087415e8f3e935b137c5758b4d135a2b0c30f8448a84f4c4ca1483d1284e2d64579861f0dbe440aa14cb4516922ba430f878721be412c15c9150a84f0f4489389258c3e1e1c8834917924a2c8458b861f283a2c6c48b8b1d0e2e2c943c3910721be412c7999150922f138448b542586ee4fc41e34925a82e50745938925168a247430f84e716821c5c5a4878702f2437a492c3d109da137c491891f0c3e1c5c4929106a6274fc498954238a6a4082a0ec53528392b1e3118ac6a84348d42c0541f8e5216bc392941ea55f14dc9578570a83f505c59e541d8966143c2ba541b8a7a4082a0cd031081e408aa0bc37d0ec950563d98766a6d714d48ae532ba6d619143a7932aa74b0a749d2541386fa1ecc1e450af853e0c94857541184f60efaa07c63b116d04061be87b10201493e18983bea0af1eb482b48b78f521d8a360c5ff08610b063a381ff249e397a02bc057116d08f60c482c10a1608f2149c2930d811bbe1c386ee867b041c19e4d8d8a6a375a523c025148d12661bc8d8c85530aa424c44cd80ba1332a06c359007e18641a38244a3b7012c8ed42e7872e0b9a4b7c12d12dd0ba602a82e8a8170e5c5df5409a80a23f40de8984a7bb1be41f193dd096d501e1c98391071e2f22a02c1b3036e238aa01c2d31d3a0b42a00c3730eb141ae08c86f920d649529ffc86f137549561989254838704140e153fd8b7a0fba9fdc3b306bd4fe62f58596806f00dc1f553f7a6c2134211ec37f059208f29fac58b080d4fce28b8509096d4fc61a5834105a54fbe0738122a47b151c3b542a186ee48f2086c013054204349be53eda2d245529f5c7790e794fa62dd864ca777179c9dd84068387125c0e149d990de2762774c21504263ba29f3d1cf07ce47ec2de82d6a7cb16c42da82d2918316cc1f642f1872e230417853e3a7c6254c2728c98a7c713ac9f0c4dd12a9027e04f801aa7bf16ec79b41c38542070a3ecc58b0fb10b3e31384b5059e12ca9eec10d00354f6e2dc86c2a7b33a241d88779035135166a281b91fdf06fc4c2478386821e0a6a2c98b146934f60198fee87570eac3c1498b8366268a481cd451a7a351448181bd131535160e08d449a7b06dc69e53d78b720f9a9eac02d1fde01ba8b0d16114694f4e0a092f6a7a3111c5ca4e9786ce0d941b489ca858b0b1474b53cf8542041407653cd870206249e5cf3d06bd355e0518d568a47149c292852319a14c3628380eca2c328bc13a8a2c9e1300547844f598a82383a375c6eb26191d8e29f87629db33b640c98f5894ab091401c916083b7))) (q (q (ReplayFast.packedGroup 6 0x12c2c346e1808609342c346cb8b7a4daa362c59f082249c235dc37b032d196e24f85a90dc9174e26285d30e15161e2e6922c89570e0c29c920a88af0ec498e413b8ab60e8c0d44137809e00b4370404985be0c7441a80490cd22212024c837106a490c33484aa800b00140188005001e176c20587290092101409d9119083243ba024c005005608742ed840b0c0e1aec357802f027a1c94396802d05ae12e400781370e520124a0c84570b0e0adc15c8f828b0f2ba455a8215115512462518ae888af4264207908a8093176c2024005843a176c2058607026e1cb43928729000a012409d86af0d461f8c207908b22160f2c1db8179081e422c72d8e5d221a0fc45798457273a11d41568b510642012c9078ce688af506410a82b91572358c570413b87e2104c4054049800a176c205872900922274877841901ae202a024c005043a176c20586070e4a1ca402490ef225e3b9c2d48419093e008c40587e30d5e1a8c84c9129225a221c2238923114101262ed8c12800b08742ed840b0c0e0fb41f5853d000a04ec240804908ae014c9dd88588093120429e821d0bb61ca431f829508be1b1409e84330091115e3948725225e08742ed860707d612041f681371e76124415c85ab1dce008429e849b17d2202445986e50d96165c317843308bd04ee002840b043a0fac394813b0b0e124209dc40b043a0fac052840b000a08741f58457026e1cb439480d5012a0f2c32d8879027644a243cc21d07d60fb429e872500a61004037811722b9196e6a09098892335048184005881608741f581370e5a1ca4002800b082612440048587814a3cea248c00b08ae44e406a80a521420f2c09dc215076e2ae2024cd53273a21c433540058816104c002821d07d60fb429e85db0c0e1c94027806f090205ec63793f3092218bc22f4005826e1cb42ed87290b0e3f340b884c7000a0b740fc91ae800b1ca4392872d043a196c7e6913f026e01247428e87063a20dc41a88050cd24c04441813b20ce001423a8be90011196e15681df122d161e10e83eb0bb6348209bc21d0e5a176c39481370b0e102c303803107d635048658413090243422c3c1370e5a1c9439490e3043a176c21685870cb63ed40278ddf087610b4018860700de19b4240816721a215a427c8477100221ea32dc7290e5a04dc6a090cb043a1c94871842d0b0e377c21d80310bb6131c303866d0cb6014482c84cf10be2004240847321a1196e03781671baa175c2e7905921c207e432d87e890b308742ed845f061a10cc3e7c7110b2d161e24d84a307da00ec7af44bd8462189a09bc4bd0e521c943968fd92182438c10e85db026e41ec2c387e321a1161e2d48587097e100486584c71f6a4d8482c87cf10ba466c1e992251c8611040148f5f21be34b480947cf8802206486545878b0e15a427845878b5221e48cd83d3244a1104221802921be3b745cb9012826f1cb43948a3721a215a409b44cf8bae48da09bc7290e4a1cb47ec90e3218216a425e8a3721a204dc76e844307a6214c400821d0bb611dc336868b0cfe437c870860b25c904de394872d146e434425e8725218200ac2c390df21c62e5c8098029244a21643e7884f0cd2176c09b905915e243842c18ce72196011c20084cf1f352bc6305869b0b4e35349c44137a6c23ed42b4816f026d161e394872d146e434425e872521c643042d48fd90d1611041e9885310aa227c4598af10c56161c37282ad16064e748094b038e521c943968fd9218212f465b8af1841e085479d9012946f12f439687250e52438c86085a9043a176c21786070d5e1a8c86f90e10d0e035c76e4687888e008c8cb8886897b1cb439490c10bb6102c799421d8e5a1ca42d991532626087425e90cb081e430225ec21d262612f42cc91531fc616cc396868701b6430c20790b8843b4c4c25e859922a63f8c2d985b50e5228dc3438afd0e4a16d42d9821d0b3212f49898fe30e52454c51b86871606345415c8af101b603542bc8edf0ad60eec10c8b8c95e312f439487250e5a16d42d98fe322a616649898a370d0e2c0c68a87530b5e1bbc578901906fe03541234d1581b643da581c687081e2c0c06d911496071a1c82a8afd81b6002251bca3701b6202a51bc419082643ba405d0f9081e446225ec59922a63f8c10e85b30b5e180c39685db097a202c85e8a370ef210047de871f0e2e07e47d48b02946f43a420980db21e5202e2cc91530b5e1064207931301b6444225ed1530b6616bc39484bd15e516662d985af0b6a1cb43928729101620dc4028d150b32437c8259107255e45422cccd150bb61ca4392872d0b32180c2da85af0b6608747f19153101620dc4028ee108021c7c0fc87170ef22c0c7ea821d1fc61ca4392872d0b32180c2da85af0b66454c4058837100a3b84200871f0e2e2c0c68a85db03f21de4300858d1f262bf433e8ed3146e4362769c2df1fd24abc8344d158bb61ca4392872d0b32180c2da85af0b6608747f19153101620dc4028ee108021c7c0fc87170ef218042c68d1520a63b4a68acd152006408a68ac4191a293b867708fdb2832400c207802921962fa48975003a182443484582b9042a072a7edc6870d1247347ed900320fd3b86770840f218e40a495791249dc343a4841901b08261c3487980d71dc1202e8a98fe3043a16cc2d785b50e5a) (ReplayFast.packedGroup 6 0x11f4322811886470c8c2e5800d0a1614642598859078e395c2fa888f243e02e46d48e9f094613d46bf4e9f9cae146428584b306920d5c27a8d7f1d3e3f347174e9f82fe398e0ba891c878f0c8c28c850b0966172c00683c7093e12846ca84f5242636dc74f888e878f0c8c00685cb2392398a191cd4307e2144c28585191c9a0f1c2598e91093e0c8c7ea84f509a636c42638b409fab38d4748834906ae362c7e6c2d505762ba21e3cd43001a1d343a485bf1de64c4437e82ad05960f1a721c5bf1de60b2c98886fc878f4c447268d8b1c6a128445a8e930e460f1a45ac177098a22d46e743c79c6a0d2428983510a163a541e385750ad60eec64d44f5805e0d24285817b241a035c0ce43238b5200347de8d8b1c86213c42a921f23860c8c6d884c709e90c8e017800d06b60d2428983510a16013c6ea817f1bfa01bc06880d701b6133c242915f033a078425f81610646235a7ded045059216ec08c8f7c9bab014417d80d101b64ca475e4db582e237520b2c1651b691bb635586ec9dff487c3a7874d0b2e17a440c8df09c972c8c58d86df15c5371e4488d489b6b2c545878789162535a6183921a8ddb1d3c3a5825f0dd935767518ef31b25350e6a18d4a9ab709a45928b210ca62b3a6a7c74f0e9a34926a5c00d1631350e2da874f0e9a264a692c5fb0b2d04661ad834902312b662ed8596932717fc2cb497d8e9e1d2435786448a3f176477f44b18a3a142c22d8b9708b1046606b80db0489003608c840b096200344be84db9f06473a006c119096225f42058119001a12c43138917239e083c1a8835b009a0144133804f06921d2c725866709b639846ac8df51c2a147c73644db86a20d6c133874b0cce264c26d8d9f1b4636bc6a18db50a3f19fc1268bea89b7144c1a8835b04ce1d2c33381ad06ae146456c8e1d1a9e37ac71285db061e136c28f4ad98e96199c56c8df91a96381433f8d5a95b31d2c3338dc71aba35a433f8ad89327105470c8d5d1bf23b8473e44b1801a013402780510232036c6928417023200340268051009e035c06d8d2506b60d242588db11e76091431b840f1b5112c669283510a2606b43a7874d0a32264c6fe8d4b0b6a165c2ed84db096238224c9cd2506a20d6c133874f0e9a144c1ab85191f7a35846a785b50b2e176c2ec830f09b635ac4c98d689f7b1d3c3a681a31f7a093412a8e1d1c4a16d48ff4fbd86a20d6c13383510a2606b45174d2586a20d6c1338513035a35646fa8dab1a4a38527d4ce651c9a103473b400d86b61474006801f1f5104a616f83b715e9007e06b80d101090036017840b00de059c08c835b06920d441ab85190036037c0948fa901ae03440f082ad27aa03b40bf8141271a4ca41228ebd0c6e007c6fa8d231ab239146c180430019007e2078d1f1aaa37c47088d7f003e0986039824d04c13ea6205802f00de0464285851912fa21fc6c08eb69f37107c2098e6482530464205851d0a1604a406d80d508be473c4bec97d0832103c730497d9c8a104c724411988161474285897d1f26046409480db01aa117c8e789fc8233102c017805300de0d6c28e811901ae0344042801b03c2070c8e541e186b60d240ec81df0b76091208cc40b12fa3e4c4fe840b12fa3e4c017805300de1f243a7851d06ba144c28585190b8221fc48b84d9239e354c36985e3023212dc8fe841f03c12b661278ad89f2700bc029806f0f920d6c1a483511c9a189c2e0887f122e13648e78da11aa6178c08c80a51c9637f47478d8b1a563e4c70e8269048a093c31b8e770cfe064c4eb4f9381b63e0e28e850b1a5212f422f4f5f8c1219bc3154f3385c23b9e0bb831c9dc319ec021882492fb10744be4edf86b614741a480d700de036c04282450036070c0ec497d8816014c4be87c90816014c0178d5303be37f47428ed3883239da742c2ad00de059c1ad851d01a2035c6b08d2b010a010c00d93d501be362c006c4a100191f262da87c8996f1d3c3a585e3196e1aac3304e5b912620a41db82829ac74ba44484d538e9e1d349fc47e18e9e1d2495685f70cda35346a991f51cfa1f8474c4d538e9e1d2471087e11c31353634886791c4928de3a7874b146d34b62cf874d0e920b2c2df86fd09360f64690d1851e0d2a2e6fe8e1d0e9e0d6c1a8874b04ce35843358a8b1a2b178c7324cb78e9e0d6c1a8874b0bc63c2c133866a982719d441247c98e9e1d343e446b78d6e304a65ac44707ad304e3a7874904664dc20e8c59b03a1264e17584cb13252fa63828e3d1c120b7c6dc4bc3882e38c2542c4d5239527f620e841f1c91264e1278bc291af240c46b8993036a06bc4fe4993950a06ec4c94b8d86b60d441348357060e39646f88e2f1c223954170867b049e2f120f0c35b06a209a41ab83071d0238646fc8e331cfa0b8433d824f178a098c8f181e096a32d4420a841b1c892d4673084111c912c0e20b841d1c892bce31b8e9a95e337e40258e60946f178c33549238bc219aa48bc74f0e9a17042cb48b38b46127c22083d2915f092c33548a18e9e1d3445085970b8a178c98391f51ca922ae74c932f1ca122862dd85bf114217347008e070d0a459a450c8af25fe3a6a443c5cb0b9a37d2442c66d0ccd21ee73486371cc121e671b86371c6521662cf859d1cad20de22085a5196a11da41ac37d2829202e2078b188fc7)) (q (ReplayFast.packedGroup 6 0x9f43c58eac80bf0d6c3a683490a260d4428c894d0bd6466402f8d53240a075c20482451ace055426a425f86b60d241a8826904be1acc1f8c0d70489097e006874b03aa382c3b78425164907561278425159d00d6013800d0e9e0d6c28e874d06ba144c1a8850b0e921d2c2588e611c921f2473b803503aa39ec2dd8645011648146a986d31c3217142f18df904d23a0473e824f265e2b74567888f07fa19a456b870503cd075601a820f1c92009c73087c91cee167c006874f0a3a0d74289850b0c320fc473f825f1cfa182433785c71a922244447883d233618a42d48d2704621b0c44586cd0db63a0457781d50da5097e0138e610f9239dc01a8e490b3e00343a7874b0bc612ec33686850cc63864118825f1a4e37e469085a8897700d43a6874f004e39842f1859703aa1f2473b83f1041e39242cf800d0bee22448cd85a91a4e08c470c84bb0b9a37e4502894c897739fc724919b1cee167c28587490a3212cc24f83d3168e2ba430e93a687e3009c73087c91cee39243a7874d0b7e3bcc2cb8d870b8a096a01ace49004e39843e48e770b3e12c40068749006a349c2528e7b088e16a48cd889107e239fc2df8d5316622af46fc862113890fc636c83f0894b1d3c3a493e8806b00d40ee85bf172e39ec25883f19cfe392428587490a3212cc24f8b29158218945a343d78b3e387c3e5919b0b0a159a1e3d1950b510c8e3a787490d361912119c74f06b60d443a586610cce179413341e18e9e1d249d7419f998e32c42fe859681171d3c3a485bb04661932013c323096200340138e49033e35fc7798d431c9a172c42c808b1a3e2e5c72886830be6223c449921f105207847088283208a0b242c58f7d041e09fc1258819268647c46f842839c220d241a88749050638ba0f0c0270116035468f408b804e067c6bf80390646392425881e11c22022c7288445164d07860438d43004e067c6bf8ef300720c8c006827303c20b241e3820f042e4a3472843c79c5e395c7248e4d0b961a4472d92fe833f009c1a4850b01de0f1c7288b971a3e067c68e43c781de0c8c0138e49096200343a7874d0e921d2c30c8d431c9a172c2cd86830be6223c1eb8b23162e2c8431284451576347c11886c307e23bfc9188e59078e37c21f8c00d0a161d2428c85bf03aa12ec7258e5687af350c6ca43c7a43e19a442884cf0e061c144458b5b0c3a2cca013c323096200343a7874d09ea009c2da83c70882264c58b43c7804e16d41e380ef064600341eb93110e9a1d2437e87250e660ab47408e33094222d21ebc0ef0e9e1d342858519097639fc4c986c0804f13d41e3802701de0c8c258800d0a161d2428c83d70b7e12ec1f885cb0ae239fc2528b471652187c8e245718fce46146b143f19cee3a4422084a516510f5e27a85a5078e009c19184b1001a1d3c3a687490e961b141f88e7708822cc459983d7165e186c2cb884f0ce617143348e8f111648c42f08dfd1d261c0442843f18d8a13d419184b107e211043418b2e87e313d42d28323001a0fc47578d270ae216a21f8c6c509ea0c8c1f8800d1c321a142188b208d8b0f1c006866d0d8a246433684f50b4a18641e38027064600343a7835b0e9a0d2473b8e9508820f5c429802f113e077410792f51d1e1aa4918824501922a2a48cc66d09ea18641e38027064612c41f8800d0f0a1b2475789191cee11042188b16923316942e585f31122466c3f385a91a4d13d61e38323096200343a7874909ea39ec2dd86450cda353c73b86c58b96462227ac3c701de0c8c1f8800d0e9e1d3498886c50b7e128427a8b1a8d8b0f1c077931106460fc400686c50bda10c42508b1a8d8b0f1c0779311064612c41f8800d0d8a33542528b1b08623c143a7874d0e922e5c2dd8d2b0b2e17f432246c581de0d2428580870886067c59489a7094a03e407a8e9115ca24641988ad88ae3466c44886c4878f142c28c83c71de612cc2b84d638b961a0c8da4cd59d362e5c69b46c1893e2c6a2b8c6c10ae20f1a65ac3490a160b240c0812501aa06722b8c323096215c473d8ef31cfe0fc40068749093e2c6c5a38b290862187c3028b4485070f0c1db8b13160e189414145a9804632d22b8cef31cfe16a401c800d0e9e1d245cb85bb0116191469390450cda008c2b88e770b96358c2f945718692144c1a8850b0e921d2c3568e87078a15c40b246c1878e00e419184b10e9e0d241a887490d8211042218e9f0b6a33547828b970116191468d8d170d5a0f1469f83b916113c162da800d0e9e1d346978eaf1c42165c2ef85d91c02160c74c4e9f9a96365619183f108612b6671d874f0e9a0d441ab85b50b2e177c2ed83071c0e3aa41708af88d830c8c258800d162e0fc43a7874d086216d44c943c7864612c46c386c126220f1c594849f23fa3652360c4410886363c5cb8d0a878f0c8c1f8800d06921d241ab9311078e16fc2da93211b2a10c472543c787e21d3c3a685130a320f1c2688d97098a2c7427ac6c10b2d0f1e27a84c7078e35bc2eb93611ae913d61f8874f0e9a144c28c84f509a64d846ba8ad9099e362c43188971e092b663a7874d15b113d658e85970bb610c21e3c74d0e9612fc2638d6f26c235d402583f722fa218c16e88970e423c142ed8d8a86470c8c2df874d0e923bcc98886fd05960d5c1a4800d271a2c643a78749090e) (q (ReplayFast.packedGroup 6 0xf4c74c85e30b2e16fc74d849f00ee34bc0648d6502720ff471084631c02253412582c903b2083c48942c99c42003415683d71b1e0b2471b82a107e10ff611a82fd07a601dc06a8d2e8273007434880d51c4101de11a82fd07a61d3c74c85e30b3e00743a591752336224403b8053001a17bc2e681391c010f4e00e846509621d3c3a68b970b7607842cb866d0b8a178c1408d3285fb1d3c3a68e511caa16ec141c5e30b2d08d600e84650962003433c82351ca216ec04584a51aa638441078df1049e244a11ac00d0b8e007433c859f0bde23bc44941658a1614649888ef30965017e01a801d08ca12c43a7835b0e9a0d447458e4d172e16ec0458d2b1aa6165c70e84431bfa178c7478269049e2b4201ac01d08ca12c43a7874d0a16146401a805f1c9a3a3c22085e30b2e16fc74884b3093e1194289850b0ae6059202fc05f1caa1d343a785e30b2e16fc72b801d0d06166c029802f001a0d6c28e850b0a3212cc1418df10b9a17bc44988951052470c17e8e1107a638bc11a8da907fa038c06a91ed00350ff6717834906ae35fc99082bb09210f4e00e800d196a35fc2b484a302ea13e217ec6830b361b846aa8a370192092c47b8d1e85071d343a785e30b2e16fc72b801d0d06166c029800d23324a9416e828326660bf46d48e590b921b3426487e4850700743418465096200342fb889310520a0a02fc05f00a604e212fc3c3076e2c1a09ccd530b7e46642f584090272144c28c93331259017e00e84410d06186423284b1001a1d3c3a6850b0a32097c02f85e30b2e16fc1e98e070966127c59442cf859e22ca1e9c5cd0bc61a0c2cd874f0e9617cc448919b0fce0004457858684bf0074341800d04be035469983c7804615a441b425f803a1104341859b08ca12c43a7874d0bc6165c2df825f1c0e142c3a485190966127c6678cd10d521d4c705425f8b9a1d343a785e30b2e16fc00e800d04be1a4c90c425f801a008c349800d07a6127c2414231849628da02fc6c3165d00d600e86730ca2186423284b1001a00d402f82730d860f1c139859b0ce619441ad8351046203241368d55129a1b846f8423184e618641ad8349048a347c2228217173d017e01a85c7003a19cc30484650962003411885bf00be097c6a4888f1126228c40083fd1aaa032c68f844508e50ff632b824b04aa25346f8425f801a007423284b1046216fc02f80350b8e097c006801d07fa466c8ba848381aa34da1fec4bb11650b3e8cd825e80bf19cc328861908ca142c28c8e110d86389c220805e846300d4017801d0ce6194430c84650962077416782311c221b0c1e3c441198d0b3e01781dd041e166c00e800d059e347c2228d4925ce3d7a167c02f03ba083c2e3859b003a00342208f5f107a097e44888be806b00bc00e86730c1218640068e4d0b4a110401a8e1d04be0774757820f078e34aa12fc5bf1d22007472684410ce6194430c84650962142c28c84b3093e333c35f849f0f6a05962b48ccc806b3934328801d08ca12c4285851904e61b0c01a85bf1d22017e259849f199d00d600e8465096209cc32883511aa63cdc6fe88c9049e2f7a00ec027006a007430c816504be017c732425f82323cea0b2c035004e059402f8e4482cb0b3c01a805f003a0594342802701b638520b2c027001a142c28c825f00be39b42fb8891233621346c18ef31cde12cc24f8b4516360d241a887490e961aac353848302ca39ca12fc05f003a166c013800d04be466c44885ef0b92221c95c8e7082cb0f140b242cf806a0ff4167451f8e9a1d2472144f58d9a1622167c01d0cde166c013800d0a16146402f8e451c2a3524448919b248616a44268d231b0608c47799279059e39bc156849f0b020f4c3128753175e1af473944bba336371a02fc00d00bd0ff601a801d0c320ff40178053084a034408c8edf27ea07721fec027001a391499788912336009c722825f07fa21347798d8287fb38c4722827306920d4428585191cde12cc1e1849f07e30edc585425f804e391400691fd1cde387c7de8d82803b009c00e8e451cd2097c73286b71c2a0fc4736867b27be083c006932f112620a49c080d11ab10fc69ef820f172e348c011825f1cca167c006869f03c210ec69a885323361f7444893871ab215fc7838df484bf1adc2dd897d0d5e097a1aece131cd9097e006835b06a21d2c2178d310a3e356c736401d8f9200747268e8b0b76354c6fe802f00a6109474281de803b1d3c3a6850b0e921d2c28c801d0bc6165c33085bb0b7e1a9c7288e9b1d42075c24184b3093e2d1c5a487891685075e9508cb6803b036c00e41d5a606489202fc425163100760ea805f04be38840eb91850039097e12f93df1d31097e006932f1122466c00e825f004609f606b8d2e84bf0074006802f03ba16fc9128e9a803b003494684a5003a34e20eac00d06b60d447288e551c2216ec6a98df104d2075202fc00d00be075c45585bb1aa622820ebc59f001a3b0c712405f8f9200343a7851d06ba144c28588912336017c7108b970b76345c6a986d3004637ac69a843b03c21acc39b8d2d0e7d017e448919b001a017c74c8b971a66008c42692251ab9017e006867b00be1094590405f86b61d341a4805f0bce48141f8405f8cf6224c414820f06b60d443a4874b00be09a412f8e090082093c3598add15b6) (ReplayFast.packedGroup 6 0x13844ab46878d0e261c0de88fe8d0f06cc0db88e48cc7080c31d465b818a4d6a32bc203050e09b231dc3ad1fad18a62af825e8c3b15643bd461b8f5a4122307c645027917be2b085ee8bfb153472f44ff9e3a13fc85a45f7814208fa2c3c4870b0d17be3ce87f28b7f1e2443745ab8f5a35da179c2f306bd0b061cd82c08b53188436a459f874a1df22cdc17f09ad161e30286c68b0b0864109909c8b07188c36a45818f6e08e22b8c00d0012085470c449d86b612722b3c0a508b5147e24487b50aed136e93693b6897b167c014888c84bf031412f44bba5ae4bf2258c0c5265112963ce91a2893b003412044918f5a40aa241c37b078511ee062930888e70e943d192a287fb0ec413743f1801a242a1ecc6f30f5a37a21ebc6f90e250f4e31d9344879f0e1c31e8764879b1ec431e9316878f151499143b98a7e12d21aec3a3259d0c8e30286c88643155c26842fd8aae134a165c3a31ded0b268488ff504323b32144c2972285098e1bc91f684bf0eb48af423d851221c211ac60b0c1e09b20f0c58b0b2219220ecc2e1049e079a0cfc5ab005248d432d416580a24bba09cc3730c42149c3ad41198fba214c1ed40fd80da2c6203bd1cf014a189a02fc05f0826107c7e181a31e4d017e02f81a31e52105c792405f9f8e105c7e040359a8a26ba013c02907b1007629c8834801b1464289874d0e9e003400e86270b82245c013805f00ee38cc07e849b1d6e184c7c18e191a8639dc08c85eb246217a47308e7d08f63a04268867b0069046626c8df91cc22bc497c88a51d02178473e40fd80be009c03b8e33003a245c2e2887f055a0034289835106ae146407e8e770f92176c2ef8e611d0213441838db5116a36bc68c8d8681fb017c01380771c66007448b800d02323bcc6c3817701fa39f42f185e50bc239845788dcf1d0103f6013805f00ee38cc08c8ef31b0e05dc2f6801d122e171443f82ad0b82189c00687490e96194407e8e190fc222548eb91c3064213e41da83b90aca3a1c3de86f904c6184a07ec02700be01dc71981191de6361c0bb801d10fe0ab400684bd1a52349c73d8d4911221fb40c980fc8233017c013801d122e17140068e7f25fe009c02f800d003a245c43f82ad1cfe16741a4807706ae0b5471985c51122223c921921f0dca1b3474085e70bd239846fc8af11b6a090c2678daf05ba12fc68c4077804e017c00e887f055a245c2e08627001a142c28c82cb208a39fc25b8d870c26128c7c18e1900ee39dc2ce81191cfa19ec131833102ea25e208cc5e30bca17847308af102ca3a0203bc01d10fe0b2c2e090450a16146425b8eb70bfe245a02fc01d0c4e18dc08c4027803a009c0cf81390bda01dc43f87490e960d5c0ec8b3700be40f437c87410f0a2cf459f8afb135241946d6405f803a245c38e805e83b3007448b871b00bf009c0cf81390bda017c00e4027804e067e09c85ed08ca007431385c10e9e1d3475b86131f06067c91881d8833f119400e86131f063adc09c85ed0c4e067c0eccd4d08f62cea0cfc513003a170426c8519122e178426884650c263e0c09c85ed00ee189c59a81d9033e3bcc822873c83b3144c00e85c109b2146426884650c263e0c09c85ed00ee189c006835106ae127425181d923fa0c1c39f8785046a078431f8e691c6e380497c8040846b38547068deb25f238aa0f0c7490e961a445a68b0116b22d5c6d6917f0ea9067e6c18d791b1e067c6cb41d99cde3a6c7138ea9033f18fc348803482cb1b3496092450dc904e603b801d122e21fc2e086270a260d4428585190272352c2168e8b1cca2e5c6948d2b02ca47f4822823d1d2212dc6c58613094618fc0cf81d90bc23a4c26884c5032628820eccdfd1c3a0d6c1a882691d1e19fc1278bf2833f399428985190bd23a4c26884c519c1059600e8d4b085a01dc7458d291c3a04e47328465122e21fc2e08627001a1d3c3a685130a3238d40b28dfd246217a47478e9309a219fc2628ce904c6478c3094165a5f2160c74985e11d1d04e600e83cf08423e4a03bc01d0c4e18641ad834900ee091443f850b0a32029404991cf00c64f74309408b9a7a03b203bc01d08ca3e0c30984bd09b621fc1ad851d0a1614640678063010a4f7202fd1e310fd00d62628b4c804f00742e0803d0a1614641e6401d803a11942588027001a1d3c3a680350b6a1f24722805f00ee39a4220819e80ef009c3e48e450b6a007423284b1001a1d3c3a6874b172e07841918d230d5a39b42218e730b2e176c2fe8cb31ce1017e01380350f92017c70a801d08ca12c4336868b03c239a202fc035004e1f2479d820f1c8a16d400e8465096200343a7874b01163abc7348d230b4a11042d48853113e017c336867306b9017e3a7874d25ea47fc7364035803a009c00680351c8a399403b8e690d06017c1e38d2280bf035400e80271c8a399403b8e69001a385402f8d23027237d423180c91ab104e6013801d1c8a399403b8e691c2a110423284b106920d4409c825f1c6104e600e80271c8a01dc734800d0a3e4ae47378e710b920b3a02fc6830b3e1a1c49d805f1cda15fc6ac4077804e39142cf801d08ca12c40068b9703c21294691866d041e008c221917510a6466c3ee8891270e356402f857f1cda171c2f7405f910e0a0201ac03500be0074006874f0e9a00bc11a82fd02ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1464139802b02fa00c416685b92502471c8ad8647087619b434e8b19016a059439884b6816b02d4695841f1a4d02d600683f5016a002420f8dd8816b008410980b51bfa093c412827f000e4ddc41340b5816a08c21fac00d1d1e378470285a1061f3b1c2e69372859f117c11942cd963202e401582cd00a609cc0be82cf157d0b36166802a85d737f46fa84151bf10b3e13981d59f360752166c0310a3a142c1ab85190ffe4bbc0768233013e117a119c50b0a3248e2118c41f1bf1079e28985192572135446141d9883e2c620eac5711cf5015600681d500aa37720eac215042634ba0bec00d06b60d2411f9281093900ae05c802b1cee393407fc419163100ae07f8273000a00343a7874900560024724802902fa39f42e3867b03b227f425e843b0c9a16dc0ea8e7e83b300340048e490052083c8f98805112227f4997417d8d3a05f4006835b0a3a0d24285874908b64a2a0bec0c9046500ae00280ff02fa00aa03cc07900663cba0bec41b163100ae348800d1b9205f41098d1f005637c40068dc90b4227f437080c91aa900ae0068dc902fa084c68f802b00a201bc4fe80fc82fb0d6c1398349001a05f411f869103b239540f38df101923b846aa41e780560d5c28c816500a21ffc07691dc83b30d6c1398349001a08fc01585190d3a49740ec85e50fe205940288093256907666f8800d1b921684139835b06a2092c1338f0b1c8a2d443f1417d8d222aec5a8817d0d3a2b120bed2a11caa00346e48df1049e3b8435b8d550192347a07fc0b901fe39344fe800d1b92394410a835b04e60d241208aba81ff142c28e845904e602e4002800d01fe16940f385c302fa08c434281d9001215c4014937483b308c4006841b03b20b3c6f14231801a0d6c139834904821d3c3a68dd91cee0854220868b172a2e7c20686c31a2a165a0bec74f0e9a05f20f3c7310009076634285a5005208541fa40ff9cf63a2c20d87311d1600343a7874d0b863a6c07f817d8b8a165a07fc00d1bba00a40ea40b98e6a001202ac2171a1d002e5658ab7049e002a013cced17ce194c674400b801a378410a8e98800b001474a80271ce6002c289851916321cb402a84d10172103c1188e5c817336ec756835106ae079c07f40558e5a13147564005804e39cc0068de70b42105c0028ead098a1c1a002c0051d4e009c739800b082e172c0068de70b421c9c2fa8eab1122223c402921f148e02e443e8d991b7635b40be80e300aa476c95c8e0a800b009c739800b000a382c95c80271ce6105c28985191d5a13449a54005882e00346f385a1009600147568cbb254e4b02002c04b001a379c20b85cb0b423c1c121888f05ba487c00240ff9c160c3c33240b5849e1ada013cf971d5a144c1a883570a3202d472e80271b76135426488c31c160c3c1758c55083a100474a4027816a3e5c756802719723a52013c00d1bce39742d6802900161d343a485c9083a075412d92131d56366444882cd01c605f48cd868d004e00cc24d93c70d8902d67cb80ff0bd617742038ead1d2a382c6dd84c905d64a0c05a873681ff3e5c756800d1bce144c28c80ff1d2a16840ec8cbb111e19a42038dbb09aa4a6c4618e0a880f002c118c0310ffd07667cb8ead01fe3a542e4800b0a26146420f8e8700a640d431b82db080e3a9c7508d6d09aa0744999888f1c1619a412a804303d103fe3a7874d03b102d674e8d98801739041ad835106ae02d4716800b009a01440278d6d04ce382c6dd8305049a03fa005c00b1c164a847398b1903cf1d3c3a68417081e3a5472e85df03b316cc2cb400b9c8202d40ec8dbb03ce39cc44192971022201400541e79b76011c72082df0e9e1d340f385e7046216642cb42318e9e3a543a082490d9e39720f3cdbb03c6390428985191d5a1354264896e83b3390405a8e2d03b2205441f81e70ef23ab42ea82e10e7e1d3c3a691e10bba12fc38586cd1d5616c42cb41e79c8202d471681d9102e218c40a91d7102220140f1834906a20f141ad8e730462079c7538269049e002c1db8bca801700346f38413082e103c7438e951cba002c31b8d3f10763a82118c1e31c8200346f3851306a20d5c28c8ead060e13441708d191b320adc77341e78096175c716800505ba0edc3f740058bc21d343a58721097e0fe420b80051d2907663a7874b03b239cc0258e3f19ce48fc1258ea712463ab20ecc7791d5a175417081d903ce08c475340b581b6390405a86d31d2a1cfc743874f0e9a1c0470580d5254a17a42cb8d3f088a3a9c2dc85c70cf20a0472e4701801a379c2d085cd0bea224444788050cd248544398d991b76038c027877902f6476c73946d3816a39043a7874d0692142c3a483570a321b4c70587011d5a176c2cb85b127ca16cc75584b31c951c061a883570dfe35a2369c0d517ae111205ace87016a106472e40b59d0e1b4c28e850b1bbe104c73980b50dcb035422f46d3883e3a52362ce5d1d4200346f3835b0a3a0d242858d3f048e118410c93d0888b3a84743800d1bce0d6c28e83490a16117c69f8247088a08645ca46c181ce45e41a091548d7f0d4c1a282d08d6f084c494409f812a027a357c09b20490486016801b01220482355c6ab0d5e2d0c2728b408d5f13ac2708b4a8d57247449084dd123d1a4e9f186928d5316ec3df469b80264a22349cc9b1946) (ReplayFast.packedGroup 6 0x104c57e40e1805200ac00281cd1bbe038406d851d0a161b92070c5130a161ae42d980310e9e1d243a580e1085215cc14887bc839b0d5c014800500561ae4394801f0e5e0734006834905a6142c28c84b315d203c61ab8351060e00341a482d304fe127c71d8e0701e23aa213fc35706a20c1c7178df101e239620e6c00d06ae0d24169835b0a3a144c1a8850b0e9214642ef80d503f22f5c3038247061216cc09b84b308c2064c8e081ad1ca234bc0e6849f1d3507365b889e1011230920d6c1ad039a2db430f8b74839b18943108c26835b30a45bb86231879067e71982b91cfd00ae014801f000a00341a4835700561cbc169402b800a007c01481ad0e5e0d242858519005616cc0188ddf07da12dc0bd8d5724ed00ae394804f0e5e00ac28c850b096607340cf82bb04fe0edc71d42bb876e38ba13fc49f1832103c40683b71c61067e0068dc31c4e38ac70886cd033d07361a8834907862b820d6c749000a1cbc00f802b06a20d241e185130a161d2c28c8729039a13543de857304fe12cc0d682bb1816304426f8c0e85770af415d41ad8a32144c26a835706a20c247068da3035a38aa15dcc39001a0d6c1a4847f04f60aec1208b72857b1464397850b096600341ad834908fe0aec12082bd059b035c02a42bd96d6137c5b842bb8e9e1d242d7864484ff11fc6ef402b855a1cbc0c9802d0692142c28c8729005605ec0719277024e355c6ef84b280571d24397835106920f0c289850b0e960d5c28c830909aa10040e687bd0ae6059428c851309aa0d5c1a8830903ce0d241e1800d005609fc6cd8dbf252a0edc8b98c4a8057146428984d506ae0d441848da501a200aa13fc5190a26135415c8db71c0e3aa41db82df0992312a0f3c00d1c1a370c15c8e26839b1d3c3a686011a4906b617184c9180d064e00681931b8a378c15d8d728327233415c82bd1af5015600680551b86345c10c8e2082cb177c0fc412985c63822070c6ad0c8d02e60068de5056e365a015c35b06a2099c71e8d511c1a37b4264824d121900a600f8005005200ac72680b9163100ae0068e3506920d5c0709403005503860068dd905720adc7488e9d1b1502e605c840f1cc902e60068dd91c6a38741a4835106ae038405c82b71b1604dc6d892a1078637f4182812881c3014c0068e351c3a0d241a8835705a200b409b806f1b621fec9508dfd25ee04a205cc02b254202e43918e4d0a16146474884b3093e2ba205ccdfd1c6a0d441ab8e93060e03c2015ce1d001a37640be8ab5042a084c0e64029803e00ac01480b926be036c950803104fe2c6205cc00d1bb238d46fe9293002600b40188d8b1c9a0adc3528803101219a490f91d701724b540708f331d25038625f87791cca103c26740b99bfa0d441ab82dd060e21443bc8e64805300ac0068dd9003e38d4002834906ae36c405c82ad05a60b4474e802d1c9a4d7c2d680291bfa011c0e788030cd248fc3918e92817336c4015800d1bb2007c71a851d0a260d44285835701720ae415b8e911b163a740168e4d26be0c146fe82df01b6033c06a8e771ac206b4695845b0346110c53940b98056007c05c805101b64a84037803104fe305a05ccdb11c6a0d441ab83051bfa0b7c0b6893c8057007c06d8e77001a376471a83490a26142c1ab802b02f60b446c591550ae60adc2b489e503260354695402b86a2144c58c81a91b62007c06d8e77001a376471a83490a160d5c7698e4d0ae6060c2b48e9d05a63a4415c8a6b0346033c6b0401f817200ac0b281e701b6034470e8e65001a37641ad83490a260d4428587490e96358402280d71a5608fc0ce915f04262c64070830f091211fc325840f1d16393400f8dfd04ce304c3338e8e81c300346ec817f030236c40708d8a83cf00ac06d8165017200ac0688d6103ae3a3c9508dfd01ae38742e883271a55073669592811d1505960b281e70056001416681cd16310c3e3438933138d07360eb800d0e621cac1fa80d704fa073469d8e09061e37920e6c1d704fa0fd400685c90be222440e68805078236fa13ec67b0d0a3a6420e86371ca907362e483f503ae224444788050cd246ec203805504fa106476381cd1a6600046734419801a37846f1860909e9101e1ad82730692003411f874f0e921acc31b84070c8e1c342c582db1a8d101e20e8d1e84fb00346ee8ec704f90b360f3816500560014166873107ea2c0c443800d0c6e105c6e68e690d0a17c44488805080d0b360f3816500560014398872b07ea0b344478669083238248dd80d11ad5106628c851309a200341668891100a4d2c6e684079d8e035c69143c19d8e344a0b2c1e7005609cc00f816500a20d6c1a8841883cf00ac1ad8351080e0f046f5805103ce106617d817f0ffe394c2588ebc83cf007c0b2c1e71631007e0b2805106b614741a883570a3200c46ea801f0ca90f061e08b190b9a105c20e8e151c22075c31b8e251c42074444888051076035c68b440781b600aa0f3c1e716050f0600680db1b8500ae58c8005017200ac2228e1d078239dc28e85130a161d243a584191f36393402980310ae6101a222c005083e144c28c872b13fa00c420b87ff150a3982203c7bd25de1ad4167c0d5059d0fd600685a10b3a378a166cf070bea1724704427f96a23ea205ace1d1c32105470a402b817200143a7850b0e92)) (q (ReplayFast.packedGroup 6 0x40148043000a007c0148001008e1b64006835706920b4c2ce8417083e4a846e6802b1cc218dc73480491cda171c0e88891100a20ec0e58d23042a035470a4049801a373437686a71c2a05f410a868516e9011e0238bc31c7610746a985bd1c5d011e20b841f083a0124023804d00aa354c43d8b0280ab16f42db8e50809b39fc5798e568093107420f84170092354c02685bd1cfe075c751404d93fa075c72a40498e9e1d345818e6f1cda16f49184047882e00342e392a1160639bc6e68e9d1b0607448e8921480874a84581400b88a23e22003d17f1b6500060008005000e1af435a801f00522c641ad851d0a1627f4018800b026e3a74021806f019e0354042845f022e0fa2021c00d0a261464029804d09a60124001400b8062147428582ce800f007c0068029000a000458c8007026e0d441a483c30cda010c023800b076e370c6f58d790b4217349b99214808f00341ab834905a20d4457a8ae1060e1c8c0c940438692142c8aa800d06ae007c1688351078600a400287490e96010c5898b1515c2268c0c9836f0a661b643ac87b5118e2c3c8ab8d45037a36b448a93571619010e16e83490a164554006835705a20d441e1800b0626267c3da81bf15d9002e706841f083a0aec7198031090208ca003c35106920f0c2898357060a06a4003800b1c1a37b46d2841f083a011c7198e2f01ae1a9c359887900aa304c71c400b80160edc021823105be107c6d74043801a0d6c1a486b304820b3455c400b9bd60b7c6d140078a26142c57a8a330372147c57f40018052007c002800d06920d441ab8001000e010c0be800b164202ec55d872305a62b8c0f3827b07862c12005c35106ae001c18285130a3202e4391800b016b3e5c269400b801a0d5c1a482d3006205f41a883050e9e1d343a4874b061a1c842c585e107d6191c005845300aa2b1455a827d03cd002e1ad835104d22f0c1ab8305001a17b417580b500160b7c0248d9a817317b439e85190a261354018817d0bda00343a783490e920d5c74e938505a208cc8e58bc30172015422981d481731d2c55b8ac915862ad438280b88087007c00280290002001c021872301762c0c4fe81d7083a2e3205dc74b164a0d441ab830515ee144c28c84d517d22c72021c01f06a20d5c00280290002001c182800d0692142c3a4851905a612cc0218af71c9638ec70382df1b6d010e00f80290bda2c0c029819e800f00341a4850b06ae146409b82d1000e12d4021819315c62ba4581877901e1010e006835b06921d243a68357026e0b4428c850b000e12d437e85b70482162c027851306a21d2c1e187bd0ae6035c202805516062aea003c1370692144c1a8850b0e921d2c0188233078646a43de40018052007c00287490e96038400085a1000e04dc39180431c1237b46ba85c9242a05dc12d8809100a3ad46f891c311220ed401885bd0bea1ef41f684170aca126c6fa81cf09e5010e00381370002173402180bb006208cc58c841f178638cc43c81d708a638e468d937f03a1010e1ab8351000e04dc006834905a21c8c183800106b6010c09481cd006208cc58c841f082e361c6c1863703ae114c6c78d93048e342c337821916fd07362e6874d0a161d2428c8d7f096a107412491870dfa316462b85b70c3e363a094c2e10e46365a021c5cd0b4248540bb82b704b6202440291d711220c7478382e1083e105c3918e711d02396431b81d70082074475240078002001c6f68d9f02e2010c6ba8e9d100e37c2021d215056e20248eb831d0e4604a2003c001000e36940218d7b0e464c9471e40bb9af6096c71740439d3a201c7174007800e010c6b78e9d100e36a2021d21502ee0adc40491d7063a1c8c1708db8800f16842898519008e21cc4878811082e201490a872309aa001c74e91cb1b05001e06d89fc800300346df85cd1b8a1474289850b0e921d2c28c81cd1b3604dc6b9817704b6372401882330b7a10ec1f6849b0e46379417080bb102a22543ef885103d6372c00080070086351c7858de103a2377494088bd1a1d02ee8eb91c3063e0ed43de8565017613cc6e581cf897e3d0a0e6c5cd001a0b7c02382491b923a746b990330e4613246f240e18052007c006851d0a26142c28c83f501c237146df85cd039a064c09b8d9b05be011c4398249121e19a46e4841f082e223c0048dcb0be2075c31b8de10cde37720e6c00d1b8a36fc0e68d9b02e20b7c95b41cd801a378c1ab834905a617b428e85130a16146409b84b71ae6128c60c84170e7a1de46e540e1803e00a42f680e1026e064c0e6873d0ef2073c70384a31ae90736285851906ae04dc25b8193001a0d2416985ed18324fac0e641cf8052173400f80e107ea00341ab834905a61d0c3a4874b039a3c1c6108c1f183a224444788050cd2073c0e5802106e6188400081e904864a1c0ff865305ce206a0e6c00d06ae0d24169835b0a161464581841f082e00c47308e6f252618dc0bd8e69096e08cc6c184530946348c123926881c3007c01480e100a617b40cfd1f90e79038600f802916320126289851909a60d441ab8305001a0d241698bc30056105c0bc8e6f1bea36ac02482df09be301a015c41704fd00a600f80050a261464014802b0e5e1ca40708193026e135420081cd04fe2c6420980db033d09fe73782b91c6107360068dcd1632) (ReplayFast.packedGroup 6 0xe148aa47038a0e2692380c7230e560b52267c437099d180e1c9839b281505660ac93650bff490404245978bfe180c2cb46ed8e2203c2372c5090109053600c84971f29050e0a681428dc3123c29e8d808287050c00d46d38da62abc3c98ab08da71e243c68aac8c83113c4b842eb862a0baa0e4c34d039103c632080f087bf0f7c22e46d1a78a3192367d27311111b26227822fa2fe38a2112c225045e0d7a362c61f0c422e72361c0f301ea30ca360c52d0dbe1d7227eceef23f6374a20ad1590e8a4ef491084fd08291af61d287a3259d1ae614f81f6844f1e8c11340998132006a35bc5390f56375a2b8c86922da15c2252c3a509491ad63d190488d6718bc36446a586d21e5413c88ba8c6314f404f83e5258917f61d185fc8c5b1c6c39d45c3854e18d431684cf8e361f3a253c329206d116e172915e87ff0f7423e8b1f08b507ae1d881ea87c721d4253419b83364d041a183410136024435240a9878e028c2a280a9020618c21a4c1c325e20184357407d899e4d64087810305c901d62af8dff091e15040c483ff22ba455425a81990dea0d041a483e300ea06a403e936487ff157c247810b023a0d44040936500360ffc2e143518abe123c2a08189034e457c0c9936506a24cc2267c14926ae4d64267834b068203048aa930d0d5d1ab62af82e5034e064c04893648d530e943d285f68d4f21bc13a93c28213125c0a981092585052e0a0814b0d5d1a9619e82e50d3f01ac0d2416385ca058a346c9ad0eb518c60ce834105ca06940c981450c6201aa172c0c105c91a1e9ad866505c919a633283a90a8206948af81510a221abc2cc86388ccb03049aa46618bda4c2231cd1b3110118c628885988bdb03042f641e986f60e8c0f446018f6e0d722fec2970091089e1ae82268bef0a5c8d345f5a57e460c9938079261117c63dc913687af4c2478583d68bdb02f48d983c68bd7155c94f45e7822e006c1f284b489e702a427945e580021482118c53904610b6e93d84d30e360b6a2f0c7a10c8517562428ec08ba31ecc29c8dd688eb0a1c23a45c78a7615ca23cc53708f1171630f89c28b87157c8a745ad8a721daa2d0d3f125ed1666357903f0109117e774845e8b0b040c35745778ab6055c0d4445188a24f5a2b8c365282114fe2a6854f154d147e0c486c10a41147630c878524b1146606a850b8412021227dd14b266a078492c44f58f421872279c5370ae614446c880a323a60b32267c19703320d0428281a889871c5c74444bd8a7649f2259c3b327950e261c08d5686af0e241ab425783fe095a1a7c34f0a2a1e02258c37310de1894816449d8dd615048d9915c885746649fb43f18d8e182c36442a78a7e1bc43d488b70c6a18b43b38737068617ec420859684ff1bc49a3417d871248f20b1c1a7034a14140be400f8026003c0b141e7936a2d540de8926812f21fc22e4035874e0a1c101826703de079c153849d281a0d7c1bc80970cae07c42588035105a3444033827f027a08d405d866084ff0fc405d87d0806b0a1c10183a70cae099c0f784b101ba00d412f92eb26124d6c282851102a222b43e8842b010a09fc230801b00d2122a258c0dd0d3e1224243813d006a00bc9ad806e893b0e9c143820304ce07bc0f382a723ba06341af8379013a024c04b849d0e1d12b60778194893b055c9754429885226146868a34885306bc0da89a2854f0e9c143820304ce195c3a5874d0e9e10a491886390fa1079e1d38343054a0a9c8ee81e688eb0e9c101826703de1d241c3847523ba06349cf4475870e1d241d38203281a47940f3446f8cba47aa22fc5851d9d0d761bb835c88b30c549d2424f852a093a227c78d0bf91116006847481771e8405d402b889e00aa214c34909391096212926e883300346e141398f2604e220ac36b2769084610c8210880f4b8c7cc4253872a094a200c36b277d0fd61c093ec87af15849ec42c5801a0b121e0c33127810d5e3cc900e84df0e943d1826e83d74af40f593088677124c25a424f814a47ba126c273049e3cc4126906c864f1d249d8431f870a17da18ec485249104d614e8134857f0c4c14e82be82d31bcc0b4430f86564e62186c7891b590c2606d8578859b11fc16643078ab647a2182d2750a6a3faa175c29d27550b9e2a6877485c71e1c72f424f8ca213fc128824f1e210b7e242927485a7403483b82131db50b462429250859f233c469881f0fae4e4c19d83be859b14dc86e42bd8a6a491a15dc7a107f9029e3d59104812f0e9c101826d03120e141af82a5054e075c04b80a7003509fe13687bf04cd02e62cb80b90bb210c213ec3d7239e4952134c55b0099096e1d680c50349092613a922284871e840e842338aae08c63d5857481c303843bf41eb817a3cba09dc37b0a763d1409d915483d3457c9718dbc827704ec03c8dfa83af080c0eb41e78406195c14381d784ce45ec354823e83ab12dc70184b283a314ec97d41cf85f63af20e6c1cd0f0e1e3c58941cd96b61e5458a41cb8ab2199a0cfc41508de489c9a14193a2be05f61a0819c82530ddc97940f18c66165a070c5e109f6467205dc7191b4d02e6305828280eb1b4425686fc80ab155c261404d8a6e11fc2bb404986fa18c2023cc1b1fbd010e0a0814b013d00ae306807d087100a60298074803f00c41f440058fd20c240f940019632))) (q (q (ReplayFast.packedGroup 6 0xe94373822c89f704cc0988a70870b199433480bd1b7a18e48d9834301361abc0ab9046832f161c2d540a1870a02840cb435f84f2272217ac9d9136d0aae4d68cfc845b1aa41bd83a503121d2c3ce9259264e460c7f08e2309f64b64116859f06be0bd415542f38ac20ec497192bf2612062c3a5837d0bde388c10682f28b034ffc50044eb8d86278c07b8a20832f4afc984800f05d2065a241c2910905129e062825f0cca096c282851102a216641fa4283a2b20a0a248c37d09211256272802b166d0f361e68bfa87fb455c18f43f19b5a2f021e7c28b0746080c19b43cda0ae2fc21e2cd19034d0cde062934d04b50c7e6d689ea850732544378b8684af0314126825b251e0d149a6424d852e129a11cc54b19d907d63d6901083d3188c65541c98a9a325a015c0750abe097c015407580ea246a0c9ca570c4a2ab208fcba90c3e2e9a03ac1c1036e01d2078c11d0216030e05f80c3003502be4dc886f13dd01d653f8049809206dc2e1807509de018c544407586f62cb492586ae809306f40db898c805700ac137804912ca06f403a802b0abe012450481e909d6330203ac0750092259203ac049036e2a32024c049005601d449b855f037a274c0f484eb17c901d603a8049126d01d60db8a5d0093246c015804900ea0b2c1d1855f0352054c97186af05ca00b435d407580ea06dc5504075836e01d4057878d148502be07881b7009200ac8a580af08d6113c32988dd0fa60ff4275905714a103c62a681b7009200ac057846b089e194c46d88dd10661f4c1fe84eb02de05e40788a5914a21a2c08f836f149103c61cd837b0522383c0508f59073e141435d8aa514ee1cfc34586ff066d02be0db80751539012603a802b01e225d401580750392064c078802b059602bc1d18971089e23744118257009224ba0e4c0f103920a0c47041c9836603c4482419381e225d42a6897112e623c41ba868a81e306f40788a1f037a06dc0c981c903ea1e344d841f58a9a286c4e0846b0b0507261d18049852201220c9c4eb20ae263a078d409037a03c450f83c5143628744e0846b0ca6064a078c3a306f20a441e1832f143e153450d8a1d13be0dbc345407580ea00ac07881f5039224da0fac2970b0107260db8075145d03c649b80b9837a274a03ac02b0f6e07241be902b017201d414b823924b2460c078863525b603342b581f5049908e62fe9408839300ac3db82970392126411c83f1123606f418f43c58f12287218fc4ef140507260e4891a85270a0c48241c980561edc14b9015281217dc1a681c907e213bc58c4283836623c213fc27f18061e4c600427f8f121e345ff42078c4628a2078c0f120ae0a5c9b4827f26ce4c9c2fd871b002e495c363903509ad07261bd80a1063e295435d40f18de612542d5832f202a4d74358871b0e7101d614b837d079e18f43b8807503920f3c37483cd0a0a141c377877106fa0f1436b80f1040e1344141829287e3121c1f8474d87361d1c92946bd86f20a441cf43f18c0a01d43ec83f08d5b2ab44378a568d2f1c7c19488b08b27187c3118a588b0f0d2c78c4293879a0a4c28385050eaa1c0a05cc7ad20ae121c14b80750b0e18d42c984ff01711a2e3c38e7481e30e1c0784615831a4ee22b8c7950ae10ffe29e83fe8c171e5430a45778d161d3212bc27704ad136e1d48576858b0ddc35e42858fea080c1d08285281a0de416242118e8a0842167c365059d02e630580b8808f14d40234025804a25da13fc27f09b519ae0e081b91209185630f93bc8b8713ac54c4439840a081c21c43fd8c461a5a191c5c3116d01d62438322805701d40dc81c1120a01d40e0893700ea07044b2807503821ab401583fd0cd6157c4b9861502c6030405e8dbd0c720d0404d903a8c2b04240ad86150f23252c18989428c2b0d444a5894312d624bc36f829d070a0284963861487fb1e143c8879707fa260a015c55f0e9200aa356c0750d4f070428fc1bf11e109261b282488103157c247816301020304066863886a30da4353419386e609dc45d407580ea1ab20b1c5410abe0d4404d819280eb147c3ef895102c601d42b284ef202d058e2758c8c8213157c0848163013602441729365034d058e2af81090236058c9b282e50f7d147e28f86ad92a2151e0db8a7e8a3f1d242af87df0057151c8c193670f96024435693650a3e125c015817d0e4613523efc9510f9f06f44fb411b8702046c0cb469784ee1a5a3e5c55f0e9249642a3918326ce00ac28f86ac8f93194c64947bfa2be0d34372819286db3a5c1b68b688f631cac98544ff80620fba120d1cf1ba20902126c24d09fd1d962db82d88ec30de43b2823e8c671d843198f94858b0b1411f43b9891e0ee23ccc5af272d1dfe1a980ed24811df6102808480731d7c01c477b806200b425a4779809e014c8a74711848a1cdc32240f18e2203c23b2c34d07911bb63b286ed0e7503c638d872701e11dae218875d80624ff2078c0f10ec91d5665c84d08ea7162c436474fa13e1d34898867b22691d3633a868522651d0e7c6813c8cd7149c292896887e31b1c1f8866a8e7f141c381903909a11cde12285bb047d0db61b7836d14011c762748cbe8e27312462283d11885017624784d100ba4a7a16dc79f07f905260a4855f05b51c363cc83fc8e1700c48ad4039848a04f401c92408e0f) (ReplayFast.packedGroup 6 0x26211cc54d047104a6197812887b31a145624375805a48321b8c5872651075e06283ad03160a1c101837f0cc6029478781d6865b071c045832d0366139447184bf0aca37fc355432d89ca23f2187c58f0b161c820fac1f5036e06cc47a41f5921206f44c841c7838e0f640458a9b036e06cc0fa891f1b42285a0faca9b036e06cc4b68a17065a0ddc24192f101aa1fea0e3c3d905de022c0fa81c708760a2401541c7838e10ec0158349036626a20e3ca9d087600ac19681c70c820ddc14883c3074a0d243c28985061e113c2e2430f8c5a2a7a0e3c62d087600ac196834906ee09bc369865d06e2071c1ca839b061e29ea1b8ca5714b2296c1ba854d0d15071e0c286d30a4a07fc04483710dc21ab455688d10e8a1f5425681c68dc31f4c14d8ab0838f21bc1b98625038d18b621d862d005519764c38999132a0e6c3e941f583ea19740d986e10692269a370c1b312c21b840368b1909d226aa359c71d1a0119760fa83d9005646aca02464185220f2a2cfc64112e907d61ec82ef0116167c0fa8a388c5b0cb43d686f30c5a065a0fac28912c20cb413786e103ea1b4c3598291014a1f6c036861916321b3c54e865d1386113e4639157089e2912359c1f504de1b4c35946cf89d22a92359c1f504de088454f8aa107360b9c46c9159153a04e452746998d3204e232ec4e9131d180603386e884430884550459f87b2022c01591ab28110a6e0ff82770d9e04e2110c6531539071e46388cf058e207c14d81c70441147624a895489773fbc53f43d987b2022c54d81b9191d0f6604583d9097606e47f78349005512ee0dc81bf071226321ecc08b14fe0f6401583491315115e08a82d687b3022c53f81b30fc50cf6310837309750bbe5dc80b98172022c1778da114ba06cc4e942ef94ba06cc4e9906b069201b458c84e309d22fc213fc38911ad02864db827b13ad022e19e80a107b22ee4045851d07822f3c1d18457051235c43fd827f0522274c5f38beb16c62f045f682ef17dd0f6605080b997721efc49b838901710bce3ce82f285471e9414b85611b120f2c2408d9d0cba1e94903872d0d6505a61c285ed02164b540d240a195ce05a43e58169067a0b144a882c5054602843e742a3858a04243e74169867a0f640b483a30ff60a446ed906b166e137459a416982d21b9c300859e82d315943b882a30f7a0f040b4906b0fc91e361cd89ff137627d43c687d384ee1f4a3f2c601191d1dc62cf87e50ee21b9c30047e5a0d61802151c59f07820a8c300c4dd1919167e1e08c8e89070d2c77e43d9867a1f643f2859f13521f948d5849512ea46ac24a83d912e646ac1d1832f0c02120c32088d922b22594437892e8fcb254424a87e3871227da3f0c44f14351f660de891a8df3311c0ad8c8e8c630f1c01681ea87170e2c106433d8df22b9a060c0c1017a0cf408b863105c91f4e2a686530c464bb23e5c3b10ac24c2495f92e3017a04fc6af47bf892a24da151d06b06fe0a8a08dc2791361028608d80a086bf09d41af47b784ea09e45db43df88fa0304172809f07bd0c7e18f8a168ee302941bf863f052a1dc23cbc1bf143d1be637c808b037e26a237cc1c10df21a9c6ff802b12da1d9626e896a8df30e24353408ba2d64bc404d809101150f060338764861b16fc8bf830c85470cc437c83c1215e1d0439d82a32635025e24080a50c7e025c12743ff805a49da106c18b0e960ec43218d892612083495f42b38a661d141b5808907fe21bc46388d1058e1f5415946558902028c06e43378746196c19b918e8bcf14f42f3425787461edc12b4337868a0cda22ec043020e027a1ffc62501124dec43741db8902076a1eec06703021952158d2d90b162352157c1411af9086e1ee9209086611749c283fe842307fc310874504360abc108873882c717b40b1421b8e8a4b4415893830435105620a88468dfb034c984420d841a3e422cac595204e1bf23c9c0111a111e260348a06869f038c919409d813a3ac2070c50d0a2a03841a74247a7ae091a041c5210c66020a21cc4390a411dc609e824503a60d34102806b0352069428780c1022a1dfa3b2d35903860b92045c06b0a0e14140d481a70696030404582e48eab182c202471b817e4d8a083c2a5020e411a133c1fd04cd1b8e1d48665034a1c6c06e4197865e0df437186f3032d1cfe1b8930e8e7309dc826471b82a2027a2a1c47d1cf107d62a181f485ab3cf408a82d48d730c5c38046b186ca1ac228ec32507521ae20a4c14926b1087e0ff8275105e20ac40f8847043e1474124410f821e0662380c393109518b61c3862c82974d04089814b03051bbe1de86ee8ddb1bb485846ef877641da376c3b721bd1ba6030801a853f0a7c9c7462d8c5a1bb2373c06d04f90456082811500351b5e1b7837511d11b0e3c288668d774b8443746b18d624a1a25dc65309751ac642482488cd31e7c965422d8f3a08b231ec55b1fd918e629a84b6833b1abc0ce42478c26091a31ac8ed12a603e449f460b8bc64a8413545fd8b5e19142c885a68bf71d0c1a987648bef1c5c27a45ef8a62182a2e1cbdf17c204e45b040a187021d2c1d8856101424afc97193091e12003c79e93cd22d2083432187011d1116ae2d58c8882374afc332930902a21abc08d82e48b571384643459f8f0a0d722c3c20900350bce24c82f2845b)) (q (ReplayFast.packedGroup 6 0x92c045836b053a0e5405481bf028e0e8c7278cf4828f14a40c28c8b195a0224311846b0e7e1ce44108501089504fe0cd8a1e82530dc44ce81bf06e22f3c1d18e4f17d9043e1958380820f03bc0838c0320ae48bc5ea81bf13b5041e0878a1f047203061458336815303bc0838147018231940a480a901de04fc0458107028e0304676812905122e940be81bf191d05f618f89fb02fa237a094c149015203bc09f808b020e04a40a380c119da0e6c01382e711b22e948ac874d02720614512414981de03040a3813f17cd03060a2847d0181051e0778107025204fc04580a9028e0524163828903ca2dec100c9eb030a12fc0df82e283cb0a24336839b06de149c3a2843b053a1c146d688d911b64564419875b0eb21b7436d835f1382061419f82010c56226c44581e505da0c4c55c435f9b5a23643a68185095a27da163c2c701de041c57d42c781de02a409f81070252022c1b7814702920b1c0c285271b5a23648ac874d0f821d6c36c86190a86138c55d42c7897e149c18f88d922b21d6c3ac86190db2150c50d813909c626f20a4c0ef027e02a44e98149051206fc5e7414981de02a409f81070252022c1b7814713a60fc429388d922b21f043ad86d90c32150c5f5862109c62d7a0a3c149028e0afe1448238854b06fc6284239837e325a0a3c0ef020e31ac07781070252051c09f808b02922eac1ca829d030a0dbc3a281ff058e231c09c8cf2829302a450f414781de04fc5f74107a6b619940a380bd020e357a094c0a901de00ac09f808b0252052411c828909020db40608c95054a06fc51340c1a6ae4d641a580c0854b0a940df89cb095a27ba152c1bf145508e60778129029204fc04580a904720a9415f854d06ee2364186818506921d346398ddb189d0d265d98ddb17210c365008ddb144d0afe28e8cec854b00ac5a987b719ea15341bb88df0fae488c18981bf13dd08e6077813f0252052404580a9047231a46d688d9143a06143a68ba8847304a467a4149827e2fb2094c0ef027e022c0549057281e01b40948145004e2f9c0a489ed037e312a0a4c239053a05246548b8b13f632941b58185058105261ca8363062633b417388df037e1f5c1af9222828b123c0a4412981de04fc04580a9028a04a42718c52825304a42718c7c82530a942718128854b0d8c13a84a70f2d07de1b184a6828b03bc09f808b01522f3c0a281bf136d05162c381bf13ad04fe12f825b0412143c0a2813f0bcd0676189835081df1f2c077417d8fae0c32077c34900fa05f45d18ce1069203bc0be81f7033a043c04580a906d60a9467282bf0976231a15fc39b057e1f4c2df8cfd0512327a15fc523190e334414481390d190a96077817d1ae232320fbc10f17c905f60778349021e022c03e8239015213740fb817d19da087c71488c722ae397c647828919d1087e653844f19b105f603e8d71191d03be1a482a517460674087808b015201f40778c6d17e2332c189821f06a233e2077c19d021e022c0548ad501de318c13a83630626129c680835119a503be087819d01164c9c8c180ef010e05f463142a5957e0d240ce810f011601f426e81f7043e319413a93c519d5087e087819d011601f4993918301de021c0be8c6483ef043c03e8be682fb07fc13a83630626087c12482bf108e1b6440e921d02f9067608791650cca0ea4195850503ee0d0c152819c8b0f0d8c13d8bef094e2f02087c25f04b603142828511028a04fc3578599021e006a28ecddb192d14666b88a1c87030ea41c044ef83fe0e5415944bba2ae36b463144ad84ea129e1898700889f2fec5d9839b05121f4c68143f5805630b21dfc36b13a227d44f482750626488a1a4c349166a376c2c3438183ee019c152868686ef397c6784349935206fc584430d86260922171cc47191e1d3496e429f84ea266a08dc363280e287c050811111be1f5c1df8313134104463f089d28143046c050402b82220b8c015849501720a7c2b2830d11ae37fc227430d82220b8c24a82ad065a02e418684a7065f1a9c4a8430d82220b8c24a80b912a20ab4088832d04b60b8c0158f0904be1414353804f07e90b8e08880b907121a9c3ef42c589de138c4aa4111855a04441b8808a838f329c09c8ca4825326f40df8b82822304a4978809b012204441c083310959065e556846b152904a614f84bb01730ab405c8129065902e615680b924ca022a05cd06b05120b141569265038e02e40cb829f061a290c2a58139118e455c1718a44861b13745284197855a065c094808a832f0a7c0cb906b0d9e03f214fc1b703720a7c4a8829f03720c346ff832f069201b428e8c98865f0c3414f862c861b06e40d989f7053f0b140dc81b7065e25441bb8dff065e0e2428c81b90b1e0a7c1a486411712321c64f8c49061a3262320c377065e18b61a481b909ba323a2c7cdff037232841a4852589ba32a21bbc1b9036627dc197c2ad06ee0cbc29292f30659161e26e8b368a4b0ab4932806d038e14762718b188a3306e40db81970a320e2499b8dff0056254c26e851c8a33065c0dc898a895b018479e938c864b2ec43628bb2853f0c9414f4483a2fe50021b8c25b028a04fc12f85110cb603141d6806700d614641b840af815e27a2227c90709ba2422104c209017e10d404a808484bb11f490441ef83f209aa04cc25d03de) (q (ReplayFast.packedGroup 6 0xa3c0628654850b065c4a840b98172029414242a7832e19aa152c38b12050a7e48381b912a506961128d57068a0d041e380a3097e065c26e829f2402069468c802d02ad0a7e2f6896a85374cd44b9428d832e0cba144c8fb037e256a141c197123509de35e83ce84af25540df88f484a725246d68962849f239c0df8934844b065c0d6891a842307940458900832f08440d980a904720a441bc833307860d3411280a5048a18641c6861b0d6a0a240cb918f04222a7c4e188c722ae046c1738aa0844b08e414480a905221ad41bc918f032e08440d9811b0cce0ccc1e1834d00da15941128b190916090487a841d081e44cc4a09112848f09e4568423d8f92325a11ccb09037e0842112ca8d08ce2a22110c7c9179d087e09e806703bd08460548e671351076e31f824f03b6029411e4201851a095a094ceef048d005600a8128828f0d8c0a3400d801a08920edc09703b503861a380e083cb0ab419641ad82ce12520bec7490c6505360c6814c82b3054c0ac41298032166208fc47f09e5041e22f80088153047c0d98129015237cc4d440fd81a24aea054c0fd01522e8a07ec0fd051204a207ec0a9174e02a40f280fd035a153c083812906660dec979817d235608045d4836f0d162d8a100cba10d922d820d6c0a901fa04a42398baa82fb04a4199837b25e646ac23987ad24b2393c30d8619071a09cc5628ac915662af432992ec829f0d1480240a982520a2403680fd040204a41bd833325e611cc8d580a900561fdc0be8cfd186a33fc5518cbd199e2fcc3a28373073a061c271886f03fe33dc469924d053a319c0a7869682fb02a409480fd08e646ac1bd833325e608043fb853f0c96148c0d6836b163205f4108839d043e0cf45f2421f99a21f4c5fa4211830e11b41b586b319a62fdc3a28621027207fc13b839911a6493434c821109620ad420e90db067242f20bec53f02fa2a3c553868b14bd06b601581ad184a30dc177846b0da90806094861b03d303548c140fd81fa07940d98a1483cb02a454c80fd89d203f20beca95156215340be419786664bca0bec43b1562065c556858314c904a60948b08829718940f441498b0a4c9a0a3c38f249d04fe195814a825306e408fc0a91475046e1108a5c822314ac3fc873e820f00ac5b740ef86560c2c1d382af003500de0898541182a12d437a803681832e1430f8b90815f3f2c263911681531f2c08f80af0222041c05480ef028a066c0878c5d18ea2df44f6854d0182046a08fc0af01de05140cd81bf142d02be0578107023e022c1b7854b022202a40878129027e316c08d8b7916ba0a243458b7e8237022c1b7811b05122f043458c6682370614301811b177d04fe0df80ae82532e046308bc901120a6c0df8c7905123142057c107022202a407787510336043c4f880af07fa231a08fc11f0183196c08880c1037e311a08fc111025203ba088c0ef028a02a40838111023e022c0cd8a17027e15341b78147173a2d943458bb1051206fc5c54147872e15340c2808b06de0a740df814710de0acc46381ff22ae2f4c3ba8289004d051e6448bdd05120b0466b413f830a2ed466d84ef17f9047e08880ef033605240df817c8223041c1b8808b06de149c09f8dad11b245643ad8397053a04443a8814710de0794144811e83cb0dc40458107027e36b446c8111053a0e5c0a387510505051e083874501160dbc077819b015245640a38185067e1d440f282890b8607fc5cc41e5970a4aac5e641478ea2051c2c0886f27520a244e44147937e27d409c8289141d04fe1b8808b0222041c05480ef0336287c09f828919922eac0448cf305362fba09fc1851726322c2778bd4823707fc159411185ba041c3a880a901de066c1da836906e2022c0888dad094e236446f81bf22b21f5c08d829f05e9046e1df89be82230c4c0df89cd14260d444ed4107815203bc088810f020e04fc0a3811b043e080411c839b0fa60a941448c4f0646312a08dc1bf0235051e087814516f9046e08380ef0222051c087819b13da27bc0f28323023504fe0878c6a820f043c0888b7b01520444083813f030a12fc077810f037e0804045821f04a60e6c3e982a505120b8a152cc7720ae3132129cbc720ae2efa10fcc451ae2317a100c10f0182311a09fc0ef021e066c4dc813f0401043e32d810e840327bc82b89e6827f03bc0cd83b50252022c0878201139d04a60cd865b13d5041e08880ef0336041c125810f18f627c482b82a4822303bc0948111027e0d2482b8145171504fe0df80ef03362702088c0a9025204fc2a68147053a0e5c077836b022206140df817d04720b043a688d90ee61bfc9ca821f20ae0a9c6524239893605141e68bd282fb18a40608c8e822304a4077819b02220c3482b814513f50446094813f028e0dac14e80ef03360c4c0f2817d049221148ab82530dfe04441538a1c83cb066c0a4417d833605144ea41498c52285a0a3c08b0c520fd20a2c06d028904a6077819b0252092c045813f028e05240df8b870746393c5d441499396415c4dd8363053e129a0a3c13f1b5a23643a380ef033604a4125808b053a0e541b592ab095a06140a3828914021ea4271856913e6121c741414781de066c09483950496022c14e813f1b5a23643a392ab030a0dac25680a90a321e3209fcbab01de066c094813f057e) (ReplayFast.packedGroup 6 0x36ca062cc6f0972143c2298572817318945c340ad935a188430f8b9a8157188c35840a989be2c6204bc52d0dbe10f421f83e30d81022e310861f170901d63dc805d80562ce2024cc91005700ac0df81c1020223c4024856b044a040401581c103720e2402e82110312240202ec049020200ac0e081b9027215ac112807500ba02ac02481010056070449b896d125e09d40b1815b12d64f144a54075820201d202ec0a9020200ac0e08972809315ac1128101005607041da85650172031446b80a9014602ac04b402b82021f644d481d700ba02b43148c8f01c206b4055802b181a03840d680ab014602b402e862904be14441e3804904b6038c2b584e108b2022c1c2825d02d1022e0158101024e138c0348c7e809301240a984e304ba320a02ec1d7020203dc2b580ad01160894070805d017204b464682eb0df10176070805d015a03dc5e78569011615ac1cd82250f920b9c46c91591c52012433385650ea21ef40e480ab227a065c04084e502ad065e5c48c9d0b522f42080c56b032d03de0db8a1d01ee15ac0de8101044903de0db8a1d036e06f48058a1b03660124333856b032e079407b89d30ad6065c32990570f5a04940ba8f7e837b06dc2b581970fbd06de0eb80a9192906ce02481b3009202a44da41b3995e075c51541898c5225120b4c4e31885055e0e38b8a82a701242928ca082732414314896c825b058c0b440f78ad6093202ecc970093017409680f7009215ac2b2819704fe089207bc05d01ee04b623d808a81ef15ac0cb805d01ee06e40e0890081ef15ac0cb805d0092299c0db893e80bb03dc02e8049058d03de02e80490e9615ac09c818b0ac20ec49848153044a097c062824f04ae1c5c16d84c30e1a056c09681fb0512055c07b81bf04f223ac9e288f281ef03dc4a34157a3aa10cc98585e3252103de14e88ed05120ab42b580f712a604942ca86df242e3e041708f4e82a701242b58238827301740248d4480bb15ac112863100ba15ac15340978ad6065c11284dd09c60a7c09c8b1880bb0ab42b58197044a028c2a280970aba1c5c02e81570bea097c95f930905b6130c05583c702a60ac48ef83df08c20f5c985405d8e2e15740c4874b091e47542688433086a017424e91b30bc61e0c4ae4157809202b62a380e0812f15ac11281970092159404b86610d25025e2b582250146065c02480ad06ae025c0558139058a2c6209cc47d0435025e2b58049012e323a070c56b050902b62b58197009202b40db8a8309ba2a02056d3e1053d02a62b582be809315ac11291ab009211ec0cb9408809315ac024808b032e055a024c0490f3a0e94070837d055a02a40568049027206dc1168984827302b4024856b032e08b447840ad809209bc0568d7105e502b60de8049074a06cc72788fc8153362471184a5257e4c2410683010e4e0c9c12c9416809302a40d691ab009202b41378a16815b06f40544049815206b48d5816703aa0e943a584bf037a138402485610f464a7432180ad0c22101c29e89aa80930124054c91b22e2076c11381db0ad602a409c80c504de24e209cc56b015200ac0ed81e30dae022c09c856b015207540f34139818a23c40c2813904de24c209cc56b018a1d1409c81ff118e3f9c4b6815b1295079e062826f12fd078e2b580a912e5075e2b581d683b715ac0eb856b01520a4a0ebd1ab04490756354856b03aa0a8c11241d583aa09bc2b580b903e907562b5826301510696027815e833349e47be819882af07940ab81b714d1055e0f28942825b232c0de81c113fd03de31a80f7037a277207bc0f301ee27e201bc037268103160cb80c50116250c11281d7005503161128197018a04b43308764825b031423d812d09ba065c4b5412d844a14f40ed80c5076215843a580b9097e065c4a8812d263e0312096c40708661e8c05640c5834a076c100836f0ea21d1415680b90a9608940cb824d030a13740fe825f04b6143c28280c5050a09dc1ff812d02ae24bc0ea894a82af149c112819712f6138c0ab41d5a5c204e20abc1d523621b64495848304a504b605c8751044a065c0f3815708fa138c4af40c584b604b406283ad12b226044bc828b02ae253c14e83971b5a1c1417888d903c6099c19f415784ee0a2c12f85110a0a096c1048665073e05440ab8345013e0f9431d918108c107f610081db049a06141b78527017208940cb828312a225d449b859f11b2456409c875b125e18641bc82910d7a0294122894b03fa1dda141c0b9032e25c2126c19711e10806112819705360a340cb84dd055e415c48e41e7818a0a2c37141db832e147a05cc283012e076c11281b7038206f405c91ab0712299a05cc225032e159446b8989017207920edc225012e022c0ed802b051e0a0c0e081bd0402277204bc1e7044a025c31886a901460a0c2708481097e065c0db81c1078e2a043cf82b502c213ec538831526da3ed204bc1e705060b041128197036e06f44c282a30ea20ab43cf80970549079e14184e1044a12fc0db81c103ce46ac53f82252356065c64681699aae0d040b483c683cf0a0c0de81970aca0b8c12689a108b2079a171c283058f06f40e089f685830a0c11281c1058246ac1e98c94858306f40e08225134604044d942bfa66a089215ac79f23ce19a438c846f0cb2476437587cd0c5d0abe0cb8972851f))))) (q (q (q (ReplayFast.packedGroup 6 0x31f464784df1919003606a80cf01b601740b4877d0c0206340e08e6700ce0a1c148820700be060c035814101d20ecc0068e6b019e017406d806d05220a1c14a8e6701aa070410382cd00be060c03381690efa050c08880cd192905a628492b080d705a492486e500d503366428b190cce324c30f80cd226a2c543298acc80bf15e4036806700c20cc4395873502fe158c10881112396017a108c70324f9081e02e80db0af2070406780d500da399c0338061052a0a448e392b30ea617f420281ad0ac6060c914805f040b0cc4088405f98fa017c53f41ad846e08a403681ad0002033c06a8067050e0a4410385090a1a1df4300806b0409081e11b822900da06b4000805d019e035406d8287052249242b985110a2a1df43008205828203a49fd41c180ba036c76041ad80ba036c99f41a1861201720cdc141096502161028093010a10dc388419780c2019c06b80d10bfe18020adc6ef0dd905163d5900e827306ec09c413ba2461a1488e409780ba1f2c04b40cd88d2321204bcb19012e01f435b8307167e2cf4593865308d21a9204bc0811611022689d8691216502066fd80d124a101f603e863d105a2f9403e85d1012e09a433684990c9620b40408207027637ec0d081450f0e274c0cb8b6324a202240668ef0828b01f404b849904d2020409d882d028a0d740ad819b057627545b287fd1775066e4ed8b670ffa2ef20adcbe305762f7204bc7b900f90206416807d0ba22fb203ec82d02b62f942ad807d08fe49d203ec07d1236025c1088081105a156c0d0821b0f1e2f9c0cb81c117da17bc4639157035a0e140cd421b905a2fba108c2110ab6086a112c55b05bd086e3d08fde8423056c1124081905a2f3c03e815b123620b410881bb17ca20b404089d2842349fc5f2415b80fa246c0ad8097105a066a0adc1450422056c416853b0212086c3618bc117da0bac5dc421b8a7608ca108c82d17cd066e0dd89d2828b01f4270891a812f20b45e7407d8f9620b45f78307043640bc4168bc1105a051404b8bcf0f1e08445f3807d0782274c5dc8313053a485c0cd4211905a051404b8bcf0f1e40bc0d688d922b217bc0cdc6b717d9025e6ed85d102762f9c5f689d30aa21e1c04b8211177105164168307044a14d40a2819b0c7a0c7413e80ab179d08964168be4843706840cb42118f720d72106c61f1731026604c82708413162c9b742078c42187c5b04201937e188450841fd8b2629343108a948327064c54941fb9392081c5074133826204cc53c41f79e36068c7d3413b827601720fac1110669001e00385c483cf15dc3a7867f0d2245020f2c1df0c1d078e0bf83dc83b70da48de4025894600920cfc41d231a2132015c02b033d075e01584f683ab00ac23b41c9805613c20e3c02b09f1031629a82cd022e03120e0c7ab1fbd06fe4ff81b5132906f664a81b50376265a0dcc55708f106ce2178ec0833b06d45214195875e3c320c2c3410f8505a61a682050d3d058e13982d3042a085c75d41538a76197a04bc5330e8a061404b4147805633ba09cc02b1431044602e80ab935202ac3d08579248e14d40878579090a06c451e8a9b09be2a22087c0d1261102ae0ab80ab0a721eac35b85790aea11fc242850f02d2043c2bc848508fe11940a981b1151a188c5348a8908922a62087ca171406137c50a40ab82ae26a40558163032a04e46208ab1021e20b41838c7b1806337c18981110112188c68086b10f0a363209cc139060e291209cc79510d2234c3eb88cf103e1884299827b033a04e40a38a97021e31820ceca6f185620b439f8bbc832b06c44d44163830a0d948d08d05187e1d140d88aaf021e20b4183940718f2300466e829d04ea07fc04486251e0102ae0ab89a902c61e3c0ca81b1033a30ec555810f105a0c1c6398bfb19b20c4c04480aa833b1e3c1c985330c4215c44348a9b185a043c1838313027231720cac1b1032a1e3c13d8c3103ee2a7c0878c68832b1e3c299862110d2231c8ab84c11b5a065409c8197060e28ea0cbcbd9105a2a320caca69021e30120b1d1a102c6340c61c878b03622aa4087882d060e31c45fc819d19ad058e0d891a102c620b454e41638362468467891a10f1606540b183071539058e3c591a102c6298c5ef810f0d762f120b1c78b072606140ff82b302c506568d08a6d021e0c1c60486bb184d055e4d48157032a1adc0d88a9a832b33b40c48195036206cc3c78c2d19d62a6c5f38ce1021e09e4368419586ce14d40d88197032a06ce4168a9a832b46840138194832f0c1c54d4195832a11946758be70d4a330a0cad2490ae62aac5488a610a921a2a0c4d1a119d1055e4d48157032a1adc0cb85390f5615e42ba85490d6e06242328387233a186445481b304060a1c0dbc0d7274506ce0d88a5c832b065459f419783622a820cac15713520d540ca878f021e20b40d6819718d21e3c0fb827915b506b626083f0832f0c1c416878f11b245642f78197048e07da0cbc307021e2be20cac35506ce30c4183882d0aa22ee43458c22831306c452741698de23e2c3b14163a3422cba0abd1a11675054e8d09006827323443ea88cf103e09ec1b280892792065415b82ce80b3016499d412d8a6e159a04bc0f9091a38a446388d10a061f5404b852e824f2a8c0d88a228203188c53e40f79fa2068c79540e1845e) (ReplayFast.packedGroup 6 0x3e3c1d483c4800b01741c38145002e00e470b805d04ba1e6c1c3847f090a03d406880d704c62c648c987af0436003410782310a2215b43be919d0ece020c0308181032e045477980df01ca06dc0ab834d040603a400281cb190a32341e88ee3210a3c8c82e90eb203a0084130408380ba005c8c984ab024900e600b802d04ba034406b805d090a464c2ab803901061a540374083805a01840bd801b09a500e602e825d0436155c2ba838708fe121407a80d7001a1de4a1180830071005e02e80a704ee017412e879b070e11fc24280f501a2098c58c91930f5e086c1078271233a1d9c2ba850f0a2209240b38197002e05fc0a08183040608ac35f81cb1d7a055c0748c8501f21c9413a8c8d07a242fc791905d21d640747b482b7008a484207cc19f1616268c07c8ae08307097402e821b04e20e1c8ce800d095606da00bc06100ce060c3bf80168493017412e821b04e215d42ad83870ece46743cd80d104c61ebc006891b04920a1414181650e6609fc781826a8507017412e847f12360e1c13b848501ea2c648c98282850b092402e825d08fe246c10d82710aea156c1c3876704ee1e6c24280f501a2098c58c91930f5e11d413f8733050712ac141424980ba097410d82710aea156c24282488507067c27384ea84ff199c06c427780ba09743cd838708fe121407a80d101ae098c3d7821b001a09dc25c84b506760ee42b6875f0a2e065c8bd8185027a246c0af8667035247f406c40f5806203d20afc04f25aa3f940af4277a33a15d431b857c84eb44ac207910884e31eac02e423184620172131c05d04ba00341c3801d04c6504c1a68017801a035c8fe823e8027004c00b806e84df4354866867f20e9020e006940d04360e1c3a480190926020a136cf751dea3da47a684631ef509a608d8131004d099e00c8017018d098e02e87b30795097e13c8ad284bb4cb402e425b88d22c620d0c25b034241ca12dc6910cf6433a0d0c67920f103d68ad81a107d5006e28b84970efa006a042c02f00a6472c2ab80f506fe01bc06e91e90386122400d87ab010903d644e858b273503ce07980f516e10856164825b1d7e0854772425b8426085c8144259861e1bda12bc3d116310566310815884a7123c995424f823e00da126c5110ae9092634d9292808f2a0c0d789fa80171eac3788763008e50740058578848f0fac36583e880b7091c17d805b0856073e2ab805c80b70bec02d8247039e05fc075862902b9091e17d817f039e058411ec82d00b908e61a0826c846f01b444e859a8467182c44e422f8f7203f20f1c06103c508b60bc816281fb0e8414583c9068a083407e8578845321ac7fc40e194862d645a280e116ad089e7a4805c8443428c33990a4843714e402e420d86520a2c0ffc0750795058e0b18ec8838b07140e9c1d3158e2cc20e9c621041907166638ac50c4a2d5a0e0c69d0c95069e2ee9350833f067c7b0841d1ed9067e20b840f1ec9062e41c857482fb3b447598ecb0942067a0acc39103fe1054124409d86fe003404e81d30bf608fa007c15915a5003602e800d052a0a1c14891930436003c32884290bc203a40dd8a1b00fa194c50f41598ca62cfa082c105198d003e00787a10af2464c00682910dfa3442096c1b30e2a13d2008c47f0259003e007855b002104e650481af037629f2007c287052a199c007813902b2036c87a415988ca04e414382950cce003c0be8b1902b2104c875417d819e035409c8287052a199c007821b02d21df40ba816f0f123da40718fbe82b3250420f90fc82730a1c14a86670436464c00680db027205640be8b19083610340c590d5128243220c5c17302da062c09b8f7b12823dc20c5cfd112823f120bec00d2326086c14382950cce04e416f806902ea05f490680ca82fb05e47ae4159a19e05cc0b681588273036c14382950cce086c8c9800d027205d40b78159a4ea3dd41ba8fc8827303fc06780d501b60a1c14a8667001e086c8c9800d05220b7c034857902d247a43d587351a2248ac0ac8ec50ea605f42d581bb027105f622084431dd904a60d38d1081b3032c069c11b036a03a2065c17902de3eca01ec507038900ee8e382cc801f003c008d193001a0a44688400f801a0a540c5855b00760364069847f090a3e3c0d382f9239e0d340e083a90252456c29a8011001e123c964817d265500ee2ad9193001a00f493a8573044200ec1a784552456032c0d44221844215e4398803d04520dfc16c834b044d08a6110800d05220cd41d48227819e3e3a110c307007a156c93a84ff0b72088404980bd03823e3a110c2210062136a110c0310b7a16cc2dc803d1d821cf418793650eae48ac065c0cb038100f62e0803d0af6492210dc00d1235081e26284c71fa507061a0880e837f155434541ad837e06ec0d78a86827328342708a0a809304e4024418d831a2a7a0d0c5bd0b5906360d88a1c820b33243298bd881d3088411e8bd481cf0d6421c40cd8a6a0172035c1111611003602e800d0f560682006c1c100ba033c06a80db00da019c030857902d21df4300800d022e14d424984b7096a1cc437a818307d606b4166400d80da035402e80cf01b605a43be8601001a038c07381050382399c10780cd00d6055a066c0d5019e036c02e81690efa180400680e3052201b4073805f00d7155c05a84d480bf)) (q (ReplayFast.packedGroup 6 0x202c88d40af850e021e403828480f70d0498240178b9e19fc00b40718aae341a02dc0af099213147e04057876e2c22024c1e703fa079c57a831515c100ae0708c2e8053323412b8c84802f061c13340038052091c001842d08423fe47fa85cb0446005c16e802b00923e1c02d82ff1fba4004025826f10c2470c41f81c90ba6126c366875d1ffd012601580490052000c2108ff5085a3fe42e5824704420024723816b10c2218c79c91c3112e11c40e48fff0936167427f827f0b721a0c7fd402b887601c400b82dd044600a400184211fea10b47fc85cb048e0884004805b05fe3f74800804b04de00ac42f886110ca200441f87c70e1207b40ea876d0496221200bc049035201240b38003006200a421084191b82015c038804f1a3246e493b92570abe4d942a083e1095e133c00b40718422012202bc0490422088c02481670052000c2108ff5085a3fe42e58247009e016c68c91b901c63f74025826f10c2470c0e4849b021248ca024c029000610847fa842d1ff2172c12381d710ee487c1314003844200a420c8dc100ae3ae4031806d0192000c48d817902de05d47f88f871e72038c3c486af024201ec41880bb24fe46e4165804880b306e402e405780523fcc01182210012110c0e38f39010e091c06e80591fea10c407a80571f0e391c0b781f680af00a407a806d005a088400484430046091c0718f2f018601c402b8fdd009609bc42e919b0f8a09d4046849b032220c202cc08704420374014806d00c63fcc01180090886071c79c802d048e109c7fc91750462215433682290d06470c02c85e31ff6075c8df92d902de07ac0618f8702aa46e2123c221001200a425f800300d201b40648eb9048e3fcc0118443038e3ce41748f87098e3fd4213926700b23fe47ee82290b9a0a020e3c4a102ea071c8c58274848f088425f8003005201b403484211fea131c7c382e910b63ce211bc57900b9088e7f8802900da2262110c0290433121402e421182de3e1a0d4c1751e7100a602e80291fea02c47fc880b1fe6377c2fc847f0011051e01882188053051c02991cb101a3e5c44e8ff90b16201c0148ff30bd613620a3c89d042200242128ffd0b1617747fc88071fe600c431b83eb1ff619bc24081468053084400484251ffa201c7f986371ff619bc01881a9028e00a42c5848107d508661f5858b113906a6108800908fe04dc10c8ff9100e3fcc0d48f4284330844004804f0845084607f81d91fe635047fc41f7a086075a0c3d22704ed00ae435802a81eb173c2eb8ffd0afe3f7205dc2f7058500e60368038809b01743dc913700ba1ee402680a788fe15e2026c0a700ba1ee41088297051600340fb805d01762bec053805d0f72084414b828b001a061c2ab80f5009a07de3338b3f0ca6192c0e2914d0f0e2cf20c3c187010228ea0c3cb3704220e54053805d0f7200341398553030e2cd459e8abf057a18842bc8b3f08ca194c9a4418780ba0b4405440a780ba084400687690ba20884053849103ee2bec5738a3b030e2cdc59f8401157d08461458ad2840b494402e41f78be201720fac62710262e5c8cf41e3a222202c87941dd869a4e8c0c24025866600920d4c031048d0606018817d07d105fe0bf85f9101643da0bfd0ed01fe44520bec5352759009602e81e3066200940558b0881433b0402e402581ea01b402e817f016a05f4012806d00ba060403382470aae01840d4817f01b612240688423206a3e5c3aa82230e0618540cb80a122c2046c8428807214905f602e855702fe134c283922910cd04d60548ca4820f041c2fc821481db0dfc12240a182fe017403680b501a2035c24480db0c0200940c08067048e12fc03081e302ce088c26b8237032e022481a858b03c207740768b0903620282076c28302fa07dc07481b11382210c10c81a31f4902d62ab803d016a084206fc50904990226061850a804b06a40f1805d23d2155c01282051469009602e91a100ba11fc2bc878523d2155c2ac850f00c2019c036853703c605fc0c0831102ce0cac19887350e6207d425b803b004a30bc6268ca5026a32b201dc03b04910096052809f019203544b380df01da000c1a5835325763af433380e9004203dc0fb8089250200941364287a102202c8474285816241f20f1c05d030214ec8aa83431ba6035c048803d03c506a602e817f0302156c0d4834b2456019c06882e5007a03b2141cf8703463bec068800903b217e407f8ff91fea35047f9427f881617ca0ebc40b03ad075620581d484ef102c662427588160f520e4c40b0391071e20581c684df102c1fc426788160fda131c40b07e509862738b18840f104458c4145840e05120d0c1a104dd08a6820822881cf0d6c073424988fe4aca118c41b0c9d0206040805c80fb01f402e4221895601720fec319062e2b7a0f3c791122906de29d8dd3005a22e207ac0f500b9067e0da891a82471e4c13381228327003414c418b84f609e455940f58bee1e8438b886701ea17548bb8702830713b458c415d898e13147d541579f42132484b41459f86132488f40f981c6057438f926081eb155c0c540e5936a194c4ce408383fa064a01cd1cf27ce48ec25486fb0ef60faa010c1e70e9e08843a786790d0642aa00bc48f26161482002c05d04ba121400280a72395001612e80d100ba005c01c80050ab6) (ReplayFast.packedGroup 6 0x2d402e42999026017214ac63900b900ee01d805c8017002c02e422f845e017207ec0fd00b90a4e2e3805c8493092402e403d807a01720b4c16900b90896112805c836706cc02e415382a60172062c0c500b90a468f4805c851f0c1c02e401180220172146c4fd00b90a2e80f805c823f047c02e4289859a0172143c30500b90a16168805c8507375c02e41d183a2017202ac05500b9072e0e5805c85033fdc02e427f9fda017200ec01d00b909f699c805c84ef37bc02e4275a4fa0172139cf4500b909be7a3805c84db3e3c02e42679fbe0172131c79b00b9096e901805c849f449c02e424da3260172125cdd300b9091e350805c848b49fc02e424385f20172118d24900b908a693a805c8447498c02e4221889a017210fc55900b908563da805c8403156c02e41df8f7601720c2c7a700b905fe23f805c82cb1e8402e412d8aea0172082c57300b903be2b7805c81bf15b402e40b380ba035c033806d01a212248f4800d11f2037c10480b30312424c766907d088e331c33890990f421ca4082826b02ca0e9c38d80ee816701740368489041200340128f4101ae019c06883b7016609f49ce813d025902ce02e806d041200340128f4100ce02cc18d812d842a2ae2059c05d00da082406f800d004a3d0403388f900c202cc3cc813d030a087c303812d088a195c0ef85db01d243ac831912b05c21c4a0b1c05d016e47a4012806d001a15e493a801f02c603fc403908d221e0edc7a0872f02fe127c646416380ba003400f90e520fa0edc7a091a101eb03d464940b780ba47a4012806d016e058c93a90c3003e068e07f90b682c7017400690710912035c76b81a3216e18dc6ef91cf218e43140b1813d07b1068e02e800d20e2201c86280df2192082410090c6816f01748f4802500da00342fc80b11016084424480d101ae068c85d813f1daa3c7c06f804500e642fc12880b70fd6229c6fb82092179068e02e80b1003e18dc6ef91cf2682058c790813d13823b640bd922b124a3ebc0d184c714a5084602e802500da49d400f90b8841307842d34201888e19d466340ab80ba01b4033811f23d200ec6c280aa83c30784002875283fb017423f800d010e473c06b8214828f017423f800d084a051c841866f210907ee02e842d049107de8d0805c80f30c8402e403380ba00cc03c80e302be49fc93e853b241907be8d6805c80a7014c99d41ed85ae385c2d041eb8b7213fa00ac0150c0107a600680d103dd079e86b90c1040e432a0f1d099040e422a0efc37f048a06149e9924083b7122402e41d583aa03fc403909a83ab41fc0ec90808393003409f83bb0329071e6ef93db09fd057614b900882af0574395815682bb41c42638f9e82af05740ab418b83162c220e1cabd04ae2b020dfc85700b901f603e8b3a8353078c07f85f921d1037e2ec80de810b02140cfc42f0d4605562ec805d01bf181c77c86a1043a0422042c425043202ea017c89d0b16472c06b8053001a00bc79b81df00de02140e180df032d02ee05d8155016243a20cec675225a202c8854195a116202c84c4193a246202c8804189a106202c8484187a12a202c8434159a126202c842413fa0de202c838411d9e26202c78a410b8f0a15bc2f241098c3a065481340d5801a14ec70780cf02122e9480f80d4821314ec8c887b301ae15e206ac1090312033c04080d5021608bc067410b947e2cac5758b4f15ae0dac0df40cf819e323a06ac0cf2356323a067c0d508fe330c084839303121e3c06a847f0a76383c0678dff26a604740858ceb185a14c40ed83190626246c09f8c64821719b40c940cf81aa11fc24281890cda14ec707800d09fa042c325811d0326033c841410b81aa035c8c14109848633b206ac10901aa49d42ad850f049e042a08ec27b1749035606a80a3078e00b4084803a8217067c54d40d581aa042642b8a9b036a01b448d40d58312090c29d8e0f001a13f40848cc30cda096c12b80d520fe1eac13d864b064a43ca084c66d175a33ec665827b0f1e188c12d90a1213a1eac32540d5a1f20ef483f40cf84ae3382006c0d5001a033c0848187036a2a6a023c047036a06ec4c840b981723252080c0692419029e09c8623138206ec0d781008133460c325404d833a2c42006c05d2342033c00681b5030d0036026800d03aa04240f48a9e801b0134084898d0ea207240678109001a09cc0d480990106029c1c9878b164e14c40ed83191461029e0678109038e04240dc8aa08133017429d810908fe46945228109148600340848a4f04e6033c02e80a70f0a00343a881a916a61ae4051810b01320b32085c0cf0212071a04cc00d0ea2082402e8d57068a0d0405387850a7611fc8d283c7019e0424139811d021646fc5348a750632056452e80f10131072602681c903ab04244c641c9819e04246ff81c789c22a62026c0cf021201340dd8a7e83730af402e41a98212013453f41938c460c92080ca4b02022a1a06ac0d50351036e211872909a1035602e80db0979033e06a891b00ba46840268193019e036c0b4850b0c0206a4081c1031ba506a6084851b030f0134584416b92ce3cec12c8f3682ab02ec87d414b803e045c0c04121810606c4070410980ba468411e804d032503d612d8c8481c307ec4e086230401022e64a808b171e18840a58cc6818714ec02e40bb900e))) (q (q (ReplayFast.packedGroup 6 0xd401c802f03ee096c074402f8072009401780c9006a1944584800d029e4bca01cc03b006a1944012802f01920054030806d0006073c20185050a1e019c006811100be01dc03d8039014a025404f8f3d022a4f3c9c686bf008608e4966407b80da00bc006802500c2000c0e78403002a00ec02f80770222080410f80671b0a0fb48b181ed04b1017e05783b700d500ee0178015046e01b403380610076377c94088c1012a1cbc062403b804a00ec02f406b80d617e40d1406ba172202c861405f801a07fc584403b8006073c0178015046e0184036840304021444012806703ee00ea02ec05d0bf203fc83e405da11a202c83f403b822209c4397803b014a02540fa84568077082402e81a8806b00bc00a82370006073c1008511004a003401a81ff03ee01b412380610806009403382710e5e00ec47c82090352017407a9113101643d202ec1110242024c1bf82d48077009403080a5012a07d45848457022100d6012802f0192005411b806100da000c0e784030402087c2888067001a00ec10281f704e2072c3e88035060601ec02e88d500fe0a6404f83ed021a01aa02ec00d005e032400181f70396018401a830300f6005411b8271040a01b40e784030402087c2878067014a024c1018241276601740d4805f147629040c681b10c3e26c201ac00303ee072c01780c9006a000c10f81f70fa2005411b8271040a00bc030806d039e100c100851100ce235403f845d07da0a6203fc3eb0a36002c0d4403b807607640589112807744742fc9132805f00bc0068003039e1414287802503fe3604035402f801a005406e802f017e01fc11b806100da000c0e784030402087c01280670076007c0fb81cb040a09c4055820903522c240e78201001a04440768120815702bc58483b704be049c66382570152009c85f40978c9600840d48107055602a45d8402f83ee000c0308201001a005406e80c7039e00bc11780ab161100be001850f00da019c030802f00bb045c0be402f80c201b4001850f0402003400a80dd018e18040e7802f041a05049e7811100bd00be030806d0006143c0a5802f0402003400a80dd018e18040e78403043e144c012806700ba0a8479e8115012e02d48b7887104ca17f40d080af076e017a05ac16b0c9606a408381210181025e002838326f9017600181cf0222040c0368003039e017a017c00d04b6000c0e7802f01562c42017c003039e0804287806d00ce01846498111022a05f450d90210152338a00ac0030a22141401780d701a2017400a402f812e00bc012800301be0d840ed817f00c201b40e784030a0a00346498111007202bc1de83b703cd025e0bf81db005e331c012800301be0d8406b806700da01840e78403001a23e41048c9302b607241de83b7267a3b72017c00301be009401780970b62087439d4097801a01b40308003039e100c06f817f00ce00bc47c81db02aa0824059802506c2035c06886070b22177c006826b012e00140c54097843e003413580971b0a07940c540b382b206243388194812f097c0748c951616321412b861f220100be012800301be0d8406b806700da03440ed817f00c2073c2018201043e145428985110a1e003401781e10c6e46fc0578097016602d479b93a1047608ac0cb877d03364f3a05ac00d03160014126874306fe01aa059c1db02fe078400681e9074e08d432b8648812f00942db8740805f009400180df00ce01b40bf8061039e100c006802f015e0fac2de8740805f009400180df06c2035c033806d01a2076c0bf8061039e100c100821f0a221414287800d001e007c8e783eb007206040a59341027a1f44088817b0a16458407480f7016204ea007c0bb0d121a14003d121101643fa001c06d00c2003414880030206001c0ed80d101ae108c44e8755005e078409e8b3b0316109400681db113a078406b802f027a015c85190a5038a098c0074057900e051a022cf17100e3c4a003c003052201b40068229003e001c06e8f0b00ae07dc0228021012e0752022c06d0089025e0fb8057052201b4114801f020600946638b11168a0edc12b821103b242ea02bc9410005002e05c8b06800f002c00380028017041410d800d052201b4001806700c2250444e800b0b161644049864d034e008459d404583c22272005c403028602d2003c06d00c240d2001c291004a01b400680b7000617e4058880b000e08dc114801f21e241fc0ff8247076e43d40fb8291003e00f411b82090e5206a464684d10cea04d2003c0b7052200940368007003e002c1b08b09076e0722005c00d04b602dc03682910006076c0688007003e015c405800d015e04740aa82090e521cbc0228159210642240c385cf0c12131436685a307f6162442e400781ae019c036800305224d0413387850166040c3738111191e076c26289f7192632140dc800b012e325c64a800714fd02ce14e848f02f605f2001c0b702c602cc1488003076e2c24081c00d04b5000e06b802500da019c00680af211e007c31b91cf07d607f4066813d000616f401c937921290176081805c82bb057402e402f805e0172085c10b00b90426084805c853f3d2c02e414b82960172067c0cf00b9035606a805c853b249402e41f583ea017214dc2fd00b905f60be805c8303060402e407180e201720dbc1b700b9057e0af805c816b) (ReplayFast.packedGroup 6 0x76c0068619003a020c014800b004a009c48d868921023b4478b85a500e6111c01183db10a61f74047808d041e0644053827700cd00a60cf801c804f1864003849b01ae00340128eeb21523cb487f8073042e111c01185a50232023a00ec619049e0864006803a801f003c01a801c80270984013400783b6086400381550026076c0bf82190412001a009c007128200a4003821902fe004c1f3824f008a002c48d873500d601b433a8179218d01b60bc90c880d705e40358675101642f2035c80b217d0116003821902fe004c1f3800d0e6a002c44c813e805308640bf801307ce093c0068029007702cc01d80450cfa064a022d1291016441a01dc689033900a64a08006801f00a401a90a2800f086400792a1000e00ec0bf801307ce035c006806b21463b44840807f20a2111c2f180d12396000c02290a50466246c12a818317b501ae0078007007608640bf824f01ae003421280290f0a037c077800100fe472c2c8814d0006246c0db883100ae19d40ba8f7880af05d47bd400f800e08640bf801307ce093c06b81db001a02ec00580af1236003c002c0990106015c03b80052306029a02bc1db030a08bc3334029806a451433e9140800f08640bf801307ce076c00681e1000e01fc057400783b605fc0f0807f002600a401d821902fe0f9c12780070cfa025c88e4007843205fc00983e7002a001c01dc21902fe004c1f3824f03b600340128619002a0784014809f00fe078c33d806a805305fc0ed81ab000a4b6a012c025010a093c3428219001a10940434025849e086400680250cde1a144039084804b093c10c80bb0076015a00ec01d229a19ec858401d8d1e19dc8554013849e035c0bf81db043200342c580950fa201c40098025006a00a400e8081013e01b2040c035228a02748a0401d8b7616dc00e87610c9500a6006824f03b602543e88013004a00d4038858b02fe0864040809f013a42948a0845121fa0ef4014409f8d1e19dc8558451210a081c44e9092813b19f485390a30ede11448408cc904ae3392040c00d049e076c04a87d10026009401a858b043201b48a2845100fe001a036c00d049e076c04a87d10026009401a858b043201b433d90b108a201fc0f1406d801a093c0ed80950fa2004c01280350b1608648a6845100fe01ae8858207225900d601a806b0cde1a1485a406b806a452433a90a8806b19c43448681214900960bf800d01ae1e642d780130b620a7c012858b03b608642d785b3002602543e8824f01ae003404e808100d6096c145826f00fe246c09280b3006a01b204ec5af002616c414f8219001a035c3cc85b50b660254127817f039a412c8838ef12162084c0e1401383b602543e8858b049e035c0bf8219001a005403f801f013216d43cc873504e202740058013123606dc116883113824e2c0798f6f10163d9a04ec24f02fe074a038c1db012a1f442c5824f02fe0864006821d00e2005403f801f013302ec05786750d0a010c04bc80b21f901c604c821903b6087404a87d1049e035c0bf800d00e208040e7830f012e002c113801b1a2101c604e821d025a0d040ed80950fa2093c0bf8219001a086c06180970016192c068837900e1027610c81db043a02543e8824f01ae05fc006809d013e026409680c30016025c2dd864b047e03441a6915f0792344204fc09501ae003410081cf061e09cc00582271a2102762c6858b013d02562c6858b03b6087c04a816502121e041a0809d013f086c095409d83b602540b2810901ae003410f8781069a0d0439b809904320874127817f0c96025a04cc58b00fd025e00f800f016502560ed9027047a05940e880fd0e1d024e0dc87d08107076c11e810f0ccd01fe10c889c80f7324c0dd8a1a80ef05fc0ed804980ba093409c81ad0c3e06f201ac1670cfa19d403b842902fe076c0a98035066a012486f407783b603f404082810442046c0d780e480db08640b3801325be05bc0ba8f34808f033c023406b801a3e12033c083035e0382030d3270e0e192a02fc15f05ca0692027ce171a3200b41d4815108b5006600c8091036d00d612693270c95005610a80148037093404c40158c32003401f805f00d601b413880df0c96093403a80d7002a0344027815f006a20c4033801b013a0184038d15f1a21019e02f80d100d6005430c800d007e01b40af80d704e203bc03380df0c96042c03880e70c1a4b7c32282430e6d01b606f801901d64d3c085406b84e2017c06f864b049a01d400a80d10251019e3a9889c80bf09c43a9889d00bd01861a081dc80bf1c2c01c82710bf9017604181b50115010e09d867b0cea446a01dc8070cf6440201cc03b03b200e201dc03b0bf203fc873403ba1e2202c88740398162201c8724035839e03341294003839e000a017c735046d00960e9824e8017018403680250006143c0e78403002a08dc017824d023e00d401b80390382002c14681130301002e006805f0352002c0ae81c4806f01b401280610006073c2018015005e047c03388f900d600340ff803501aa0934287805d01520edc64a81f70c9600dc05681a880730184017803504fa000c282824d033201b408f8015039e100c00681f70072092c9a091fb012d00e6017800300da047c00a8061039e100c2878025001a1614140818100be2c2201ac149230500be001821f001a)) (q (ReplayFast.packedGroup 6 0x84019800f0dfe061416b802a800f000c142800b1236001c0048003000a004c000800d008e005412681f70862005c1258e17003e05e40ab401f8d22013200bc02500260004006925f004d0056009800b0851001e004800d002e423c88e867f000e07dc009800b009a246a003c009002e4474006908f0cfe0014009800b1236001c0c28015041a09a40188fc31c2e0a0200ac161002a3f0a00bc003050a07dc00980171c2e002c48d801300020034214801f004d005e0058009004607dc48d8013008e000c006802f1f463f447ce804b002d00be017824d0016246c0b68131000a004c006804d146a28b413d8156805f002c0098d10804707dc0018023050a002c48d800300c607cc96980350026011c069914709963f4470b82fb1ef605cc86a4023804607e42f4822f0016246c0098161028a011a011c1f7041a008c005891b00260034000802780420132011c20d0026002c48d80470012000400680231a22013400f81a11c2e05b4017402383e24ae43f88144803f030c1e380608023191400886468027000c1428b09006e004c00080a10006007c011800b1236088c03e823d044a003413c802702de04047d340278376009a01bc00b123600dc0dd8003050a2c2201bc01300020284001801f0046002c48d8223050a01f411e800d004e00dc13c89f6806f05d47a940238016246c0018223050a01ea00fc00100060284111801e802700040df4009802600dc0048001007a0a6c11b8b370e56016a004c02302ea0022019c001007a08dc3958078801300040b4800300160034034800901c600cc3c4805f01ba022405e81cf048a0a4c09140098012000401e82370e5601e40328f76806f00040118037001e3d5a01bc1791f59003e0018069001600040078225037e4832007c00300d2018c005800124c2073c14980f9001d008e005891a8013000c0008039221e002488b85c9004644542ce92a9112a470c034800b007a01e401b805f01c63dac14a84a31cc500de00080031f82016c0b781d680470004002800d211a002c01187312185008e0bc83b7006e2452004c001000a002439191148013000400280090e56430a004c0010072000c218803b10fe002400582b9007e24449b080228077000400582ad0076430c01f9361118a3f0201fc0010072443c2ce800d211a000c83092a9112a475c0bc80fa80771cac0024039800a1cd4000800b1132430a01bc103123500d610f83aa8063046c0d78026805f00bc7d186791f4d00be33f86911fa1001e0008006805b1084018800b00dd009e0728a1a803b0004102401b806e246c00d8c81003a0a143028001004a08dc3948735004e030c14981bf04ea017459b8029808205e40b784c51f6213348634027800208dc39a872f006e246c00e82850c0a009c0b780291f6210b4034828702ea48347ad4029811606ec0704027806e2262012c00104b9007e11e8666801f003c03c401b803a18140d98667047a0074005824d050a3442003c1df000d00560998c71025e2aa2003c2970d8d000e0008003002a007c06682310016246c003801a802b000411b828f000e002c00a891a804705c47e0401d8016246c0018ddf051e001c000801b846e005603a80470016098448d400f891e4fba003c003039e001c148801e800f00041224005800208da001c003001e0014005891b000200547b18177000d0056001800f000a202c005891b02ea00044a08f6a800b003c001800b123600040ba8004801f000c0058001005a003c79f8038801f00044a08013026e3ee44058fc0800703fc2fc800f0006250400981371f6d004e005816f1235000e007802d03b203fc00580010072246c001816f018603349068fba801f076407f800b1236003c0ba8f64801f002c48d817901fe001e005891b000e05d47aa4007800200ba002cf63100e3dca001c001020a073c8e54001800e033410c800123963e5c00181cf091e4a7c3bd92928003001c127817f03b6086400680051bbe00c431b83eb0002024c0074001800e05fc0028ddf0016246c00686370432093c3c280df0002004c0bc817502de006c01f801d01623de47e7801521a5007602190908037004c002863702fe377c127800d0036010c8db908e8037001c0bf80051bbe002c48d8013043205bc0bc87850002037c058801b1d1a015c86a80151fa1006e10c824f000a05fc6ef800d0162001c005891b02de05d40bc87850002037c33a8e1b20ea3d447d18015895e1ec40274013800a08640bf803107d6076c0498006800b093c06b817f03b60864006801b002a002c48d8013000a02ea009c01b03b6086400e815500250076005800704320144397806f005a12e2009c1db000e006c00e80130e6a002c48d80df01a2003413581b904fe1cbc25c804f01b1007606f848f0ef2036a009c73503b6002c48d80df04320344003823d021e09b404183a90e5201540bc8175078a004c7ae401b849e0864006801d007605fc0ed82190412001c0668283001a0864127801d0046076c005891b02fe035c00d80d10852088407e8025004e081c0f1867b2215009e8a490a91e5a046c128818e804b0094057867d012d0096103868f0cee4212011c023004a44b433d9098804b1a3c33b909280474474847867d2241007600e800702fe076c04281e1037246fa00ec0d1000e126c12780d702fe) (q (ReplayFast.packedGroup 3 0x3406e824b00d20a4c10f81cb00361f440789298801f07dc0028007049a028c99a828924b60922003c01d002900160018285001607dc48d8007002600142148003049a002405181fa801300943254005801607dc48d8003000e00040b4842d000a004c21480c3052609d410f87350e5e1ca414380190f120aa42cb8617068a082c0f780d31c2e032a003c00304460094004800b1236004c00e80070006018c20485910b1600040b4802d001a004401340098016246c00081cf0526004c00e8428800f000c00287850026002c000800d000e073c02c8275048a00f42188293123607ac3b5821b038e0a6c03c86130852) (ReplayFast.packedGroup 2 0x5891b0002003c0fb8007049a0022000c003050a00140fb8001000e000c149821f0fa2003404d800f018609d4029801107de006c21840118006018c0008007052600f411b800d0122003c0fb80c304ea2cdc002801323664c9c14a926b00921cc4014400d801e07dc00280010006001c061827500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33096 : (runProg 6 (evenMask 217) (s33096,get4 s33096 0) p33096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h68 h72 h80 h84 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s33096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,Z7510,(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),Z5146,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5583,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u124 Z2665 124),Z6432,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3732,Z7646,(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5261,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u72 Z2072 72),Z5711,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2851,Z6624,Z2851,Z2851⟩⟩,⟨⟨Z485,Z4924,Z7759,Z485⟩,⟨Z1402,(R (R Z5359 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u45 Z2309 45),Z5852,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3012,Z7086,Z3012,Z3012⟩⟩,⟨⟨(R u68 Z605 68),Z5053,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1532 93),Z5453,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),Z6198,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,Z7290,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,Z7529,(R u1 Z41 1)⟩,⟨Z1120,Z5172,Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z5616,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2749,Z6476,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z287 72),Z3816,Z7666,(R u72 Z287 72)⟩,⟨(R u93 Z1286 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z5737,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2871,Z6688,Z2871,Z2871⟩⟩,⟨⟨Z506,(R (R Z4947 u20 20) u84 84),Z7786,Z506⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5378 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z6066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7122,Z3051,Z3051⟩⟩,⟨⟨Z724,(R (R Z5076 u20 20) u84 84),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5479,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6246,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3296 124),Z7334,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z7553,(R u1 Z99 1)⟩,⟨Z1143,(R (R Z5203 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1936,Z5652,Z1936,Z1936⟩,⟨Z2778,Z6532,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z331 72),Z3861,Z7696,(R u72 Z331 72)⟩,⟨Z1335,(R (R Z5320 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u44 Z2193 44),(R (R Z5789 u39 39) u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2888,Z6951,Z2888,Z2888⟩⟩,⟨⟨Z541,Z4981,Z7833,Z541⟩,⟨(R u93 Z1484 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6106,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7207,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5094 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1650,(R (R Z5524 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u113 Z2558 113),Z6354,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z7362,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3647,Z7597,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1190,Z5229,Z1190,Z1190⟩,⟨Z1975,Z5679,Z1975,Z1975⟩,⟨(R Z2834 u103 103),Z6572,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4904,Z7729,(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5341 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u44 Z2246 44),(R (R Z5817 u39 39) u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z2967 u60 60),Z6996,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z561,Z5015,Z561,Z561⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u109 Z2424 109),Z6148,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3198,Z7248,Z3198,Z3198⟩⟩,⟨⟨(R Z934 u81 81),Z5120,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1752,Z5557,Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7514,(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5594,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z6444,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z3763,Z7650,Z267⟩,⟨Z1231,(R (R Z5269 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u72 Z2076 72),Z5719,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2855,Z6654,Z2855,Z2855⟩⟩,⟨⟨Z491,Z4931,Z7764,Z491⟩,⟨Z1409,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3022 u60 60),Z7091,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5060,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5457,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6210,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3267,Z7309,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7534,(R u1 Z45 1)⟩,⟨Z1125,Z5188,Z1125,Z1125⟩,⟨Z1856,Z5623,Z1856,Z1856⟩,⟨Z2756,Z6486,Z2756,Z2756⟩⟩,⟨⟨Z291,Z3826,Z7677,Z291⟩,⟨(R u93 Z1299 93),Z5299,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5742,Z2170,Z2170⟩,⟨Z2875,Z6704,Z2875,Z2875⟩⟩,⟨⟨Z510,Z4955,Z7790,Z510⟩,⟨(R u124 Z1446 124),(R (R Z5383 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3083 124),Z7146,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6256,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3301 124),Z7340,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z7559,(R u1 Z103 1)⟩,⟨Z1147,Z5209,Z1147,Z1147⟩,⟨Z1947,Z5656,Z1947,Z1947⟩,⟨Z2783,Z6540,Z2783,Z2783⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3874,Z7701,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1347,(R (R Z5326 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u44 Z2199 44),(R (R Z5795 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2892,Z6971,Z2892,Z2892⟩⟩,⟨⟨Z545,Z4992,Z7839,Z545⟩,⟨(R u93 Z1488 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6118,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7213,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5098,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z5531,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),Z6364,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3325,Z7373,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3677,Z7624,(R u72 (R u68 Z180 68) 72)⟩,⟨Z1196,(R (R Z5239 u39 39) u103 103),Z1196,Z1196⟩,⟨Z2042,(R (R Z5685 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2838 u103 103),Z6584,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4908,Z7736,(R u65 Z446 65)⟩,⟨Z1377,(R (R Z5345 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u44 Z2253 44),(R (R Z5824 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z2973 124),Z7011,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z568,Z5027,Z568,Z568⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6156,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3208,Z7253,Z3208,Z3208⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5129,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),(R (R Z5561 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2616 113),Z6402,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7520,(R u65 Z20 65)⟩,⟨Z1101,Z5163,Z1101,Z1101⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z6456,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3794,Z7655,(R u72 Z275 72)⟩,⟨(R u72 Z1241 72),Z5279,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2115 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z6664,Z2859,Z2859⟩⟩,⟨⟨Z497,(R (R Z4939 u20 20) u84 84),Z7771,Z497⟩,⟨Z1413,(R (R Z5369 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3028 124),Z7106,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z671,Z5067,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3274,Z7314,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,Z7538,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1133,(R (R Z5195 u20 20) u84 84),Z1133,Z1133⟩,⟨(R Z1865 u108 108),(R (R Z5630 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2764,Z6500,Z2764,Z2764⟩⟩,⟨⟨Z314,Z3843,Z7681,Z314⟩,⟨Z1311,Z5312,Z1311,Z1311⟩,⟨Z2182,(R (R Z5753 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2879,Z6903,Z2879,Z2879⟩⟩,⟨⟨Z519,Z4960,Z7803,Z519⟩,⟨(R u124 Z1455 124),(R (R Z5388 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2337 45),Z6086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3091 124),Z7169,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5084 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1595 93),Z5495,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6272,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,Z7348,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,Z7572,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,Z5215,Z1158,Z1158⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3878,Z7711,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1354,(R (R Z5331 u20 20) u84 84),Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z5800,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),Z6976,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,(R (R Z5004 u39 39) u103 103),Z7847,Z550⟩,⟨(R u93 Z1492 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6128,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z7232,Z3158,Z3158⟩⟩,⟨⟨(R Z908 u17 17),Z5106,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1723,Z5535,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6370,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3331,Z7384,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z194,Z3694,Z7634,Z194⟩,⟨Z1200,Z5247,Z1200,Z1200⟩,⟨(R (R Z2052 u8 8) u39 39),Z5694,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2842,Z6596,Z2842,Z2842⟩⟩,⟨⟨Z462,(R (R Z4913 u39 39) u103 103),Z7742,Z462⟩,⟨Z1386,(R (R Z5350 u20 20) u84 84),Z1386,Z1386⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5833 u39 39) u103 103),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z2984 124),Z7030,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z5032 u39 39) u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1508 29),Z5436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),Z6178,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3233,Z7261,Z3233,Z3233⟩⟩,⟨⟨Z980,Z5137,Z980,Z980⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R (R Z2650 u20 20) u60 60),Z6412,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3422,Z7501,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7525,(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5167 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5610,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2734,Z6464,Z2734,Z2734⟩⟩,⟨⟨Z282,Z3800,Z7659,Z282⟩,⟨(R Z1249 u84 84),(R (R Z5285 u39 39) u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2128 109),Z5732,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2866,Z6676,Z2866,Z2866⟩⟩,⟨⟨Z501,(R (R Z4943 u20 20) u84 84),Z7775,Z501⟩,⟨Z1425,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6058,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3032 124),Z7113,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5072,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6232,Z2522,Z2522⟩,⟨(R u124 Z3291 124),Z7318,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,Z7543,(R u65 Z69 65)⟩,⟨Z1137,(R (R Z5199 u20 20) u84 84),Z1137,Z1137⟩,⟨(R (R Z1920 u97 97) u103 103),Z5639,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2773,Z6520,Z2773,Z2773⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3854,Z7689,(R (R Z325 u8 8) u39 39)⟩,⟨Z1322,(R (R Z5316 u20 20) u84 84),Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R (R Z5763 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2884,Z6947,Z2884,Z2884⟩⟩,⟨⟨Z534,Z4973,Z7811,Z534⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),Z6094,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3100 124),Z7203,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z787 16),Z5090,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1624,(R (R Z5513 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2554 113),Z6288,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3309 124),Z7354,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7587,(R u65 Z127 65)⟩,⟨Z1177,Z5220,Z1177,Z1177⟩,⟨Z1971,Z5670,Z1971,Z1971⟩,⟨Z2815,Z6564,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z395 72),Z3882,Z7723,(R u72 Z395 72)⟩,⟨Z1358,(R (R Z5336 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z5805,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨Z556,Z5008,Z556,Z556⟩,⟨(R u93 Z1496 93),(R (R Z5414 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6136,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3181,Z7242,Z3181,Z3181⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5113,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),(R (R Z5551 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,Z7391,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,Z7639,(R u65 Z221 65)⟩,⟨Z1210,Z5254,Z1210,Z1210⟩,⟨Z2067,Z5704,Z2067,Z2067⟩,⟨Z2846,Z6610,Z2846,Z2846⟩⟩,⟨⟨Z478,Z4917,Z7747,Z478⟩,⟨Z1393,(R (R Z5354 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R u44 Z2268 44) u60 60),Z5841,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z2988 124),Z7082,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5038,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6188,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3242,Z7278,Z3242,Z3242⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5141,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z5573,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6420,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3455,Z7506,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7511,(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5586,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u124 Z2668 124),Z6434,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7647,(R u65 Z239 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5262,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2073,Z5716,Z2073,Z2073⟩,⟨Z2852,Z6625,Z2852,Z2852⟩⟩,⟨⟨Z486,Z4926,Z7760,Z486⟩,⟨Z1406,(R (R Z5362 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z5858,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3015,Z7087,Z3015,Z3015⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5056,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6200,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,Z7291,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7530,(R u1 Z42 1)⟩,⟨Z1121,Z5174,Z1121,Z1121⟩,⟨Z1850,(R (R Z5617 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2750,Z6478,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z288 72),Z3818,Z7673,(R u72 Z288 72)⟩,⟨(R u93 Z1287 93),Z5294,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z5738,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2872,Z6692,Z2872,Z2872⟩⟩,⟨⟨Z507,(R (R Z4948 u20 20) u84 84),Z7787,Z507⟩,⟨Z1440,(R (R Z5380 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3079 124),Z7133,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5077 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1582 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6248,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3297 124),Z7337,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7554,(R u1 Z100 1)⟩,⟨Z1144,(R (R Z5204 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1937,Z5653,Z1937,Z1937⟩,⟨Z2780,Z6534,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z332 72),Z3866,Z7697,(R u72 Z332 72)⟩,⟨Z1336,(R (R Z5321 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u44 Z2196 44),(R (R Z5790 u39 39) u103 103),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2889,Z6953,Z2889,Z2889⟩⟩,⟨⟨Z542,(R (R Z4983 u39 39) u103 103),Z7835,Z542⟩,⟨(R u93 Z1485 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,Z7209,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5095,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1653 u80 80),Z5526,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,Z6356,Z2574,Z2574⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3649,Z7601,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1193,Z5231,Z1193,Z1193⟩,⟨Z1976,(R (R Z5680 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2835,Z6578,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4905 u20 20) u84 84),Z7731,(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5342 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u44 Z2247 44),(R (R Z5819 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z2969 u60 60),Z6997,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z562,Z5020,Z562,Z562⟩,⟨(R u29 Z1501 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2433 u103 103),Z6150,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3205,Z7249,Z3205,Z3205⟩⟩,⟨⟨Z936,Z5121,Z936,Z936⟩,⟨Z1753,Z5558,Z1753,Z1753⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3380,Z7492,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7516,(R u1 Z12 1)⟩,⟨(R u93 Z1083 93),Z5158,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6448,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3765,Z7651,(R Z268 u8 8)⟩,⟨(R u72 Z1235 72),Z5271,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2077 u103 103),Z5724,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2856,Z6656,Z2856,Z2856⟩⟩,⟨⟨Z492,Z4932,Z7765,Z492⟩,⟨Z1410,(R (R Z5366 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6036,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z7092,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5062,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1552,Z5458,Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3268,Z7310,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3564,Z7535,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1128,Z5192,Z1128,Z1128⟩,⟨(R u68 Z1857 68),Z5624,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2757,Z6488,Z2757,Z2757⟩⟩,⟨⟨Z293,Z3827,Z7678,Z293⟩,⟨(R Z1304 u81 81),Z5301,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2171,Z5748,Z2171,Z2171⟩,⟨Z2876,Z6708,Z2876,Z2876⟩⟩,⟨⟨Z511,Z4956,Z7792,Z511⟩,⟨(R u124 Z1449 124),(R (R Z5384 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2334 45),Z6080,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3085 124),Z7159,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5081 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6260,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3302 124),Z7341,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7560,(R u1 Z104 1)⟩,⟨Z1148,Z5211,Z1148,Z1148⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨Z2784,Z6546,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z382 72),Z3875,Z7704,(R u72 Z382 72)⟩,⟨Z1348,(R (R Z5328 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨Z2893,Z6972,Z2893,Z2893⟩⟩,⟨⟨Z546,(R (R Z4994 u39 39) u103 103),Z7844,Z546⟩,⟨(R u93 Z1489 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6120,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7214,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5100,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),Z5532,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3326,Z7375,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3689,Z7625,(R u68 Z182 68)⟩,⟨Z1197,Z5242,Z1197,Z1197⟩,⟨Z2044,(R (R Z5686 u39 39) u103 103),Z2044,Z2044⟩,⟨(R Z2839 u103 103),Z6586,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4909,Z7737,(R u65 Z447 65)⟩,⟨Z1380,(R (R Z5346 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u44 Z2255 44),(R (R Z5826 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z2975 124),Z7026,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5029 u39 39) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6164,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3209,Z7257,Z3209,Z3209⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5130 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),(R (R Z5562 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2617 113),Z6404,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3388,Z7498,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7521,(R u65 Z21 65)⟩,⟨Z1107,Z5164,Z1107,Z1107⟩,⟨(R u44 Z1823 44),Z5603,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2720 113),Z6458,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3795,Z7656,(R u72 Z276 72)⟩,⟨Z1242,Z5281,Z1242,Z1242⟩,⟨(R u109 Z2116 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2860,Z6668,Z2860,Z2860⟩⟩,⟨⟨Z498,(R (R Z4940 u20 20) u84 84),Z7772,Z498⟩,⟨Z1414,(R (R Z5371 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6052,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),Z7108,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z682 16),Z5068,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1557 29),Z5463,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3278,Z7315,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7540,(R u65 Z66 65)⟩,⟨Z1134,(R (R Z5196 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6504,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),Z3847,Z7682,(R Z321 u8 8)⟩,⟨Z1315,(R (R Z5313 u20 20) u84 84),Z1315,Z1315⟩,⟨(R Z2183 u108 108),Z5754,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2880,Z6905,Z2880,Z2880⟩⟩,⟨⟨Z522,Z4961,Z7804,Z522⟩,⟨(R u124 Z1458 124),(R (R Z5389 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),Z6088,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),Z7174,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5086 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1604,Z5497,Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z6274,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3306,Z7349,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,Z7573,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,Z5216,Z1161,Z1161⟩,⟨Z1963,(R (R Z5664 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2796,Z6554,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z389 72),Z3879,Z7718,(R u72 Z389 72)⟩,⟨Z1355,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z5801,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2933 113),Z6981,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z5005,Z7850,Z551⟩,⟨(R u93 Z1493 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6130,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3169,Z7234,Z3169,Z3169⟩⟩,⟨⟨Z926,(R (R Z5107 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1733 u33 33),Z5536,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2589 49),Z6371,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3335,Z7386,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3696,Z7635,(R u1 Z195 1)⟩,⟨Z1201,Z5249,Z1201,Z1201⟩,⟨(R (R Z2053 u8 8) u39 39),Z5696,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2843,Z6600,Z2843,Z2843⟩⟩,⟨⟨Z471,Z4914,Z7743,Z471⟩,⟨Z1389,(R (R Z5351 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5834 u39 39) u103 103),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z2985 124),Z7039,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5034 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),Z5437,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6180,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3234,Z7266,Z3234,Z3234⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5138,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5568,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2651 u20 20),Z6414,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3427,Z7502,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3527,Z7526,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1117,(R (R Z5168 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1830,Z5612,Z1830,Z1830⟩,⟨Z2736,Z6470,Z2736,Z2736⟩⟩,⟨⟨(R u72 Z284 72),Z3810,Z7661,(R u72 Z284 72)⟩,⟨Z1254,(R (R Z5286 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨Z2867,Z6680,Z2867,Z2867⟩⟩,⟨⟨Z502,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z7782,Z502⟩,⟨(R Z1434 u20 20),(R (R Z5375 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2324 109),Z6060,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3033 124),Z7114,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5073 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z5474,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6240,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3293,Z7319,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,Z7544,(R u65 Z70 65)⟩,⟨Z1139,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1139,Z1139⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨Z2774,Z6524,Z2774,Z2774⟩⟩,⟨⟨(R Z326 u39 39),Z3855,Z7691,(R Z326 u39 39)⟩,⟨Z1323,(R (R Z5317 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2187,Z5768,Z2187,Z2187⟩,⟨Z2885,Z6948,Z2885,Z2885⟩⟩,⟨⟨Z536,Z4974,Z7812,Z536⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6096,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7204,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z789 16),Z5091,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1625 16),Z5515,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2555 113),Z6292,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3310,Z7356,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7592,(R u65 Z128 65)⟩,⟨Z1179,Z5221,Z1179,Z1179⟩,⟨Z1972,(R (R Z5672 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2817,Z6566,Z2817,Z2817⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3883,Z7724,(R u72 (R u68 Z398 68) 72)⟩,⟨Z1359,(R (R Z5338 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2241,Z5806,Z2241,Z2241⟩,⟨Z2953,Z6987,Z2953,Z2953⟩⟩,⟨⟨Z557,Z5010,Z557,Z557⟩,⟨(R u93 Z1497 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6138,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3182,Z7243,Z3182,Z3182⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5114,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z5552,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3727,Z7642,(R u65 Z226 65)⟩,⟨Z1216,Z5257,Z1216,Z1216⟩,⟨Z2068,Z5707,Z2068,Z2068⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨Z481,Z4919,Z7754,Z481⟩,⟨Z1394,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z5842,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,Z7083,Z2992,Z2992⟩⟩,⟨⟨(R u68 Z593 68),Z5041,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1529 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6192,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3258,Z7279,Z3258,Z3258⟩⟩,⟨⟨(R Z988 u81 81),Z5142,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5575,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u124 Z2659 124),Z6426,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3456,Z7507,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7512,(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z5151,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5590 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u124 Z2671 124),Z6436,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z244,Z3741,Z7648,Z244⟩,⟨Z1229,Z5263,Z1229,Z1229⟩,⟨(R u72 Z2074 72),(R (R Z5717 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2853,Z6626,Z2853,Z2853⟩⟩,⟨⟨Z488,(R (R Z4929 u39 39) u103 103),Z7761,Z488⟩,⟨Z1407,(R (R Z5363 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z5871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5057 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5455,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6202,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3264,Z7307,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7531,(R u1 Z43 1)⟩,⟨Z1122,Z5179,Z1122,Z1122⟩,⟨(R u68 Z1851 68),Z5618,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2754,Z6480,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z289 72),Z3823,Z7674,(R u72 Z289 72)⟩,⟨(R u93 Z1292 93),Z5296,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨Z2873,Z6696,Z2873,Z2873⟩⟩,⟨⟨Z508,(R (R Z4950 u20 20) u84 84),Z7788,Z508⟩,⟨Z1442,(R (R Z5381 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u45 Z2331 45),Z6070,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3080 124),Z7137,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5078 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6252,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3299,Z7338,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7555,(R u1 Z101 1)⟩,⟨Z1145,(R (R Z5207 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1940,Z5654,Z1940,Z1940⟩,⟨Z2781,Z6536,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z334 72),Z3868,Z7699,(R u72 Z334 72)⟩,⟨Z1344,(R (R Z5323 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u44 Z2197 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2890,Z6955,Z2890,Z2890⟩⟩,⟨⟨Z543,Z4985,Z7836,Z543⟩,⟨(R u93 Z1486 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6114,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7210,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5096,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1654,Z5528,Z1654,Z1654⟩,⟨Z2575,Z6360,Z2575,Z2575⟩,⟨Z3323,Z7366,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3651,Z7604,(R u68 Z176 68)⟩,⟨Z1194,Z5233,Z1194,Z1194⟩,⟨Z2030,(R (R Z5681 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2836 u103 103),Z6580,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4906,Z7733,(R u65 Z440 65)⟩,⟨Z1374,(R (R Z5343 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u44 Z2249 44),(R (R Z5822 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z2970 u60 60),Z7004,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z563,(R (R Z5021 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6152,Z2435,Z2435⟩,⟨Z3206,Z7251,Z3206,Z3206⟩⟩,⟨⟨Z954,Z5122,Z954,Z954⟩,⟨Z1756,(R (R Z5559 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3382,Z7493,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3496,Z7517,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1091 u81 81),Z5159,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1819,(R (R Z5600 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z6452,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3767,Z7652,(R Z269 u8 8)⟩,⟨Z1236,(R (R Z5277 u39 39) u103 103),Z1236,Z1236⟩,⟨(R u45 Z2084 45),(R (R Z5725 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2857,Z6658,Z2857,Z2857⟩⟩,⟨⟨Z495,(R (R Z4937 u20 20) u84 84),Z7767,Z495⟩,⟨Z1411,(R (R Z5367 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6046,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3024 u60 60),Z7093,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5065 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6214,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3272,Z7311,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,Z7536,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1131,(R (R Z5193 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u68 Z1860 68),(R (R Z5626 u39 39) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2762,Z6492,Z2762,Z2762⟩⟩,⟨⟨Z298,Z3829,Z7679,Z298⟩,⟨Z1307,Z5308,Z1307,Z1307⟩,⟨Z2179,Z5749,Z2179,Z2179⟩,⟨Z2877,Z6712,Z2877,Z2877⟩⟩,⟨⟨Z512,Z4957,Z7793,Z512⟩,⟨Z1451,(R (R Z5385 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z6082,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3087 124),Z7162,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z776,(R (R Z5082 u20 20) u84 84),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6262,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3303 124),Z7345,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,Z7562,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1154,Z5213,Z1154,Z1154⟩,⟨Z1950,Z5659,Z1950,Z1950⟩,⟨Z2785,Z6548,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z383 72),Z3876,Z7706,(R u72 Z383 72)⟩,⟨Z1349,(R (R Z5329 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2233,Z5797,Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6973,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4996,Z7845,Z547⟩,⟨(R u93 Z1490 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6122,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7223,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5101,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),Z5533,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3327,Z7376,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3690,Z7629,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1198,Z5243,Z1198,Z1198⟩,⟨Z2047,Z5687,Z2047,Z2047⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨Z455,Z4910,Z7738,Z455⟩,⟨Z1382,(R (R Z5347 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u44 Z2257 44),(R (R Z5827 u39 39) u103 103),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z2976 124),Z7027,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z5030 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2469,Z6168,Z2469,Z2469⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩,⟨⟨(R Z962 u17 17),Z5132,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1762 u97 97),(R (R Z5564 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2628,Z6408,Z2628,Z2628⟩,⟨Z3413,Z7499,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7522,(R u65 Z24 65)⟩,⟨Z1108,(R (R Z5165 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1824,Z5606,Z1824,Z1824⟩,⟨(R u113 Z2726 113),Z6460,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3797,Z7657,(R u72 Z277 72)⟩,⟨(R u72 Z1243 72),Z5283,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2121 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2863,Z6672,Z2863,Z2863⟩⟩,⟨⟨Z499,(R (R Z4941 u20 20) u84 84),Z7773,Z499⟩,⟨Z1416,(R (R Z5372 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2321 109),Z6054,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3030 124),Z7109,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z696,Z5069,Z696,Z696⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6224,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3279,Z7316,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,Z7541,(R u65 Z67 65)⟩,⟨Z1135,(R (R Z5197 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z5634,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6512,Z2771,Z2771⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3848,Z7684,(R (R Z322 u8 8) u39 39)⟩,⟨Z1316,(R (R Z5314 u20 20) u84 84),Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z5760,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2881,Z6918,Z2881,Z2881⟩⟩,⟨⟨Z531,Z4968,Z7808,Z531⟩,⟨(R Z1460 u84 84),(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),Z6090,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3096 124),Z7184,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5087 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3307 124),Z7352,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7574,(R u65 Z125 65)⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨(R Z2808 u39 39),Z6556,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3880,Z7719,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1356,(R (R Z5333 u20 20) u84 84),Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z5802,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),Z6982,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z5006,Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6132,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3179,Z7238,Z3179,Z3179⟩⟩,⟨⟨Z927,Z5109,Z927,Z927⟩,⟨(R Z1734 u33 33),Z5541,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2590 49),Z6372,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3337,Z7389,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3710,Z7637,(R u1 Z206 1)⟩,⟨Z1203,(R (R Z5250 u39 39) u103 103),Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),Z5697,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2844,Z6606,Z2844,Z2844⟩⟩,⟨⟨Z472,Z4915,Z7744,Z472⟩,⟨Z1390,(R (R Z5352 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5837 u39 39) u103 103),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z2986 124),Z7049,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z5035 u39 39) u103 103),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1510 29),Z5439,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6184,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3235,Z7268,Z3235,Z3235⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5139,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5570,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6416,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z7527,Z35⟩,⟨Z1118,(R (R Z5170 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u44 Z1832 44),Z5613,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2742,Z6472,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z285 72),Z3811,Z7662,(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2149 44),Z5734,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2868,Z6682,Z2868,Z2868⟩⟩,⟨⟨Z503,(R (R Z4945 u20 20) u84 84),Z7783,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5376 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z6062,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3034 124),Z7117,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5074 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z5475,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6242,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3294,Z7326,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7545,(R u65 Z71 65)⟩,⟨Z1140,(R (R Z5201 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨Z2775,Z6528,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z328 72),Z3856,Z7692,(R u72 Z328 72)⟩,⟨Z1327,(R (R Z5318 u20 20) u84 84),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z5770,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2886,Z6949,Z2886,Z2886⟩⟩,⟨⟨Z537,Z4979,Z7814,Z537⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6098,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7205,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z790 16),Z5092,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),Z5520,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3314,Z7357,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7593,(R u65 Z129 65)⟩,⟨Z1180,(R (R Z5227 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨Z2818,Z6568,Z2818,Z2818⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3884,Z7725,(R (R u72 Z403 72) u80 80)⟩,⟨Z1360,(R (R Z5339 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z5813,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2964,Z6991,Z2964,Z2964⟩⟩,⟨⟨Z559,(R (R Z5013 u39 39) u103 103),Z559,Z559⟩,⟨(R u93 Z1498 93),Z5419,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6140,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,Z7244,Z3183,Z3183⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5116,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1749,Z5553,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3729,Z7643,(R u65 Z227 65)⟩,⟨(R Z1223 u20 20),Z5259,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u72 Z2069 72),(R (R Z5709 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2849,Z6616,Z2849,Z2849⟩⟩,⟨⟨Z482,(R (R Z4921 u20 20) u84 84),Z7755,Z482⟩,⟨Z1395,(R (R Z5357 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z5848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,Z7084,Z2997,Z2997⟩⟩,⟨⟨Z594,Z5042,Z594,Z594⟩,⟨(R u93 Z1530 93),Z5448,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6194,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3259,Z7285,Z3259,Z3259⟩⟩,⟨⟨Z1042,Z5143,Z1042,Z1042⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,⟨Z3458,Z7508,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7513,(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z5152,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u97 97),Z5592,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2677 u84 84),Z6440,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z247,Z3756,Z7649,Z247⟩,⟨(R u72 Z1230 72),Z5264,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2075 72),Z5718,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2854,Z6628,Z2854,Z2854⟩⟩,⟨⟨Z489,Z4930,Z7762,Z489⟩,⟨Z1408,(R (R Z5364 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6030,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3020 u60 60),Z7090,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5058,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),Z6204,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3266,Z7308,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,Z7533,(R u1 Z44 1)⟩,⟨Z1124,Z5181,Z1124,Z1124⟩,⟨(R u68 Z1854 68),Z5621,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2755,Z6484,Z2755,Z2755⟩⟩,⟨⟨Z290,Z3824,Z7676,Z290⟩,⟨(R u93 Z1293 93),Z5297,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5741,Z2161,Z2161⟩,⟨Z2874,Z6700,Z2874,Z2874⟩⟩,⟨⟨Z509,(R (R Z4951 u20 20) u84 84),Z7789,Z509⟩,⟨(R u124 Z1443 124),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2332 45),Z6072,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3082 124),Z7139,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5079 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6254,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3300,Z7339,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7558,(R u1 Z102 1)⟩,⟨Z1146,Z5208,Z1146,Z1146⟩,⟨Z1943,(R (R Z5655 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2782,Z6538,Z2782,Z2782⟩⟩,⟨⟨(R Z352 u103 103),Z3873,Z7700,(R Z352 u103 103)⟩,⟨Z1345,(R (R Z5325 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u44 Z2198 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2891,Z6957,Z2891,Z2891⟩⟩,⟨⟨Z544,Z4991,Z7838,Z544⟩,⟨(R u93 Z1487 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z6116,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7212,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z5097,Z883,Z883⟩,⟨(R Z1655 u80 80),Z5530,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6362,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3324,Z7371,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3675,Z7611,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1195,Z5236,Z1195,Z1195⟩,⟨Z2041,(R (R Z5683 u39 39) u103 103),Z2041,Z2041⟩,⟨(R Z2837 u103 103),Z6582,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4907,Z7735,(R u65 Z441 65)⟩,⟨Z1375,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1375,Z1375⟩,⟨(R u44 Z2251 44),(R (R Z5823 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z2972 u60 60),Z7008,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z565,Z5024,Z565,Z565⟩,⟨(R u29 Z1503 29),Z5430,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2452 44),Z6154,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3207,Z7252,Z3207,Z3207⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5127,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),(R (R Z5560 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2615 113),Z6400,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7518,(R u65 Z19 65)⟩,⟨Z1095,Z5161,Z1095,Z1095⟩,⟨(R u44 Z1820 44),Z5601,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2714 113),Z6454,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3793,Z7654,(R Z270 u8 8)⟩,⟨(R u72 Z1237 72),Z5278,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2110 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2858,Z6660,Z2858,Z2858⟩⟩,⟨⟨Z496,(R (R Z4938 u20 20) u84 84),Z7770,Z496⟩,⟨Z1412,(R (R Z5368 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6048,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3026 124),Z7094,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5066,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6216,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3273,Z7312,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,Z7537,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R Z5194 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u68 Z1863 68),(R (R Z5628 u39 39) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2763,Z6496,Z2763,Z2763⟩⟩,⟨⟨Z300,Z3830,Z7680,Z300⟩,⟨Z1309,Z5309,Z1309,Z1309⟩,⟨Z2180,Z5752,Z2180,Z2180⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨Z518,(R (R Z4958 u39 39) u103 103),Z7795,Z518⟩,⟨(R u124 Z1452 124),(R (R Z5386 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),Z6084,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3089 124),Z7165,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5083 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1594 93),Z5490,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6264,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3304,Z7347,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,Z7563,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R (R Z5214 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1960,Z5661,Z1960,Z1960⟩,⟨Z2786,Z6550,Z2786,Z2786⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3877,Z7708,(R u72 (R u68 Z385 68) 72)⟩,⟨Z1353,(R (R Z5330 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2235,Z5798,Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6974,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4998,Z7846,Z548⟩,⟨(R u93 Z1491 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6124,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7224,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5103,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1712,(R (R Z5534 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6369,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3691,Z7633,(R (R u68 Z191 68) u84 84)⟩,⟨Z1199,Z5246,Z1199,Z1199⟩,⟨(R Z2051 u39 39),Z5693,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,Z6592,Z2841,Z2841⟩⟩,⟨⟨Z459,Z4911,Z7740,Z459⟩,⟨Z1383,(R (R Z5348 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u44 Z2260 44),(R (R Z5828 u39 39) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z2983 124),Z7029,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z5031 u39 39) u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1507 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,Z6172,Z2475,Z2475⟩,⟨Z3216,Z7260,Z3216,Z3216⟩⟩,⟨⟨Z979,Z5136,Z979,Z979⟩,⟨(R Z1763 u97 97),(R (R Z5565 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2649 u60 60),Z6410,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3417,Z7500,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7523,(R u65 Z25 65)⟩,⟨Z1111,(R (R Z5166 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u44 Z1826 44),(R (R Z5609 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,Z6462,Z2731,Z2731⟩⟩,⟨⟨Z281,Z3799,Z7658,Z281⟩,⟨(R u72 Z1247 72),Z5284,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2122 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2864,Z6674,Z2864,Z2864⟩⟩,⟨⟨Z500,(R (R Z4942 u20 20) u84 84),Z7774,Z500⟩,⟨Z1419,(R (R Z5373 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3031 124),Z7112,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z718 u80 80),Z5071,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z5469,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6228,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3280,Z7317,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,Z7542,(R u65 Z68 65)⟩,⟨Z1136,(R (R Z5198 u20 20) u84 84),Z1136,Z1136⟩,⟨(R u109 Z1917 109),Z5637,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,Z6516,Z2772,Z2772⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3850,Z7688,(R (R Z323 u8 8) u39 39)⟩,⟨Z1321,(R (R Z5315 u20 20) u84 84),Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2882,Z6946,Z2882,Z2882⟩⟩,⟨⟨Z533,(R (R Z4971 u39 39) u103 103),Z7810,Z533⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7202,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 Z784 16),Z5088,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1623 16),Z5504,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),Z6284,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3308 124),Z7353,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7577,(R u65 Z126 65)⟩,⟨Z1172,Z5218,Z1172,Z1172⟩,⟨Z1969,Z5668,Z1969,Z1969⟩,⟨(R Z2810 u39 39),Z6560,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3881,Z7722,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1357,(R (R Z5334 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z5803,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2942,Z6983,Z2942,Z2942⟩⟩,⟨⟨Z555,Z5007,Z555,Z555⟩,⟨(R u93 Z1495 93),(R (R Z5413 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3180,Z7240,Z3180,Z3180⟩⟩,⟨⟨Z928,Z5111,Z928,Z928⟩,⟨(R Z1735 u33 33),(R (R Z5543 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3339,Z7390,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3725,Z7638,(R u1 Z207 1)⟩,⟨Z1205,Z5251,Z1205,Z1205⟩,⟨(R Z2056 u8 8),Z5703,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2845,Z6608,Z2845,Z2845⟩⟩,⟨⟨Z475,Z4916,Z7745,Z475⟩,⟨Z1392,(R (R Z5353 u20 20) u84 84),Z1392,Z1392⟩,⟨(R (R u44 Z2267 44) u60 60),Z5839,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z2987 124),Z7054,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z581 44),Z5037,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),Z6186,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3237,Z7270,Z3237,Z3237⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5140 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5571,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6418,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3452,Z7504,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,Z7528,(R u1 Z40 1)⟩,⟨Z1119,(R (R Z5171 u39 39) u103 103),Z1119,Z1119⟩,⟨(R u44 Z1835 44),Z5615,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2748,Z6474,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z286 72),Z3813,Z7663,(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),Z5736,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2869,Z6684,Z2869,Z2869⟩⟩,⟨⟨Z504,(R (R Z4946 u20 20) u84 84),Z7785,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5377 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z6064,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3035 124),Z7118,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,(R (R Z5075 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1580 93),Z5477,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6244,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3295 124),Z7332,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7552,Z88⟩,⟨Z1142,(R (R Z5202 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1934,Z5649,Z1934,Z1934⟩,⟨Z2776,Z6530,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z329 72),Z3857,Z7693,(R u72 Z329 72)⟩,⟨Z1330,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1330,Z1330⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨Z2887,Z6950,Z2887,Z2887⟩⟩,⟨⟨Z539,Z4980,Z7816,Z539⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z6100,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7206,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u16 Z793 16),Z5093,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,Z5521,Z1628,Z1628⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,Z7358,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7596,(R u65 Z130 65)⟩,⟨Z1181,Z5228,Z1181,Z1181⟩,⟨Z1974,Z5678,Z1974,Z1974⟩,⟨Z2820,Z6570,Z2820,Z2820⟩⟩,⟨⟨Z406,Z3886,Z7726,Z406⟩,⟨Z1368,(R (R Z5340 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z5816,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2965,Z6993,Z2965,Z2965⟩⟩,⟨⟨Z560,Z5014,Z560,Z560⟩,⟨(R u93 Z1499 93),Z5421,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,Z7247,Z3195,Z3195⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5119 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1751,Z5555,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z6386,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3730,Z7644,(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5260 u39 39) u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u72 Z2071 72),Z5710,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2850,Z6620,Z2850,Z2850⟩⟩,⟨⟨Z483,Z4922,Z7758,Z483⟩,⟨Z1396,(R (R Z5358 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u45 Z2305 45),Z5849,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z599 68),Z5043,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1531 93),Z5450,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6196,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,Z7289,Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1044 29),Z5144,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5582,Z1800,Z1800⟩,⟨(R u124 Z2662 124),Z6430,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3470,Z7509,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33096 ok33096)
